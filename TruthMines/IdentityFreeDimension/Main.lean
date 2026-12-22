import TruthMines.IdentityFreeDimension.Algebra
import TruthMines.IdentityFreeDimension.Count
import TruthMines.IdentityFreeDimension.Triangular
import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra

/-!
# The suffix-sum algebra of rank `k` has no multilinear identity of degree `≤ k + 1`

`multilinear_identity_of_W`: a multilinear non-associative polynomial in `n ≤ k + 1` variables
that vanishes on `W k R` vanishes on every commutative non-associative `R`-algebra.
-/

namespace TruthMines.IdentityFreeDimension

open Finset

variable {R : Type*} [CommRing R]

/-! ### Representatives of commutativity classes -/

/-- `CommRel` as a setoid. -/
def commSetoid (α : Type*) : Setoid (FreeMagma α) :=
  ⟨CommRel, ⟨CommRel.refl, CommRel.symm, CommRel.trans⟩⟩

/-- A chosen representative of the commutativity class. -/
noncomputable def rep {α : Type*} (w : FreeMagma α) : FreeMagma α :=
  (Quotient.mk (commSetoid α) w).out

theorem rep_rel {α : Type*} (w : FreeMagma α) : CommRel (rep w) w :=
  Quotient.mk_out (s := commSetoid α) w

theorem rep_eq {α : Type*} {w w' : FreeMagma α} (h : CommRel w w') : rep w = rep w' := by
  unfold rep
  rw [Quotient.sound (s := commSetoid α) h]

theorem rep_rep {α : Type*} (w : FreeMagma α) : rep (rep w) = rep w := rep_eq (rep_rel w)

/-- Group a sum by commutativity classes. -/
theorem sum_by_class {α N : Type*} [AddCommGroup N] [Module R N] [DecidableEq (FreeMagma α)]
    [DecidableRel (CommRel (α := α))] (S : Finset (FreeMagma α)) (c : FreeMagma α → R) (φ : FreeMagma α → N)
    (hφ : ∀ w w', CommRel w w' → φ w = φ w') :
    ∑ w ∈ S, c w • φ w = ∑ r ∈ S.image rep, (∑ w ∈ S with CommRel w r, c w) • φ r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := S.image rep)
    (fun w hw => Finset.mem_image_of_mem _ hw) (fun w => c w • φ w)]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨w0, _, rfl⟩ := Finset.mem_image.mp hr
  have hfil : S.filter (fun w => rep w = rep w0) = S.filter (fun w => CommRel w (rep w0)) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, h ▸ (rep_rel w).symm⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, by rw [rep_eq h, rep_rep]⟩
  rw [hfil, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hφ w (rep w0) (Finset.mem_filter.mp hw).2]

/-! ### Evaluation of polynomials -/

theorem lift_eq_sum {X A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : X → A)
    (f : FreeNonUnitalNonAssocAlgebra R X) :
    FreeNonUnitalNonAssocAlgebra.lift R x f
      = ∑ w ∈ f.coeff.support, f.coeff w • FreeMagma.lift x w := rfl

theorem W.sum_apply {k : ℕ} {ι : Type*} (s : Finset ι) (v : ι → W k R) (ρ : Fin k) :
    (∑ i ∈ s, v i) ρ = ∑ i ∈ s, v i ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, W.add_apply, ih]

/-- The canonical annotation of a tree with distinct leaves is induced by a word. -/
theorem exists_word {α : Type*} (T : FreeMagma α) (hnd : (leaves T).Nodup) :
    ∀ s p : ℕ, ∃ lam : α → ℕ, tmap (fun i => (i, lam i)) T = ann T s p := by
  classical
  induction T using FreeMagma.rec with
  | of a => intro s p; exact ⟨fun _ => p, rfl⟩
  | mul x y ihx ihy =>
    intro s p
    simp only [leaves] at hnd
    obtain ⟨hx, hy, hdis⟩ := Multiset.nodup_add.mp hnd
    have key : ∀ s1 s2 : ℕ, ∃ lam : α → ℕ, tmap (fun i => (i, lam i)) x = ann x s1 s ∧
        tmap (fun i => (i, lam i)) y = ann y s2 s := by
      intro s1 s2
      obtain ⟨l1, h1⟩ := ihx hx s1 s
      obtain ⟨l2, h2⟩ := ihy hy s2 s
      refine ⟨fun i => if i ∈ leaves x then l1 i else l2 i, ?_, ?_⟩
      · rw [← h1]; exact tmap_congr fun a ha => by simp [ha]
      · rw [← h2]; refine tmap_congr fun a ha => ?_
        have : a ∉ leaves x := fun h => Multiset.disjoint_left.mp hdis h ha
        simp [this]
    by_cases hxy : ni x ≤ ni y
    · obtain ⟨lam, h1, h2⟩ := key (s + 1) (s + 1 + ni x)
      exact ⟨lam, by simp only [ann, hxy, ↓reduceIte, tmap, h1, h2]⟩
    · obtain ⟨lam, h1, h2⟩ := key (s + 1 + ni y) (s + 1)
      exact ⟨lam, by simp only [ann, hxy, ↓reduceIte, tmap, h1, h2]⟩

section Main

variable {n k : ℕ} (f : FreeNonUnitalNonAssocAlgebra R (Fin n))

/-- A polynomial is multilinear if each monomial contains every variable exactly once. -/
def IsMultilinear : Prop :=
  ∀ w ∈ f.coeff.support, leaves w = (Finset.univ : Finset (Fin n)).val

variable {f}

theorem IsMultilinear.exists_mul (hf : IsMultilinear f) (hn : 2 ≤ n) {w : FreeMagma (Fin n)}
    (hw : w ∈ f.coeff.support) : ∃ x y, w = FreeMagma.mul x y := by
  cases w with
  | of a =>
    have := congrArg Multiset.card (hf _ hw)
    simp [leaves] at this
    omega
  | mul x y => exact ⟨x, y, rfl⟩

/-- Weak counts with labels in any `L ⊆ range k` are killed by an identity of `W k R`. -/
theorem sum_wc_eq_zero (hk : 0 < k) (hn : 2 ≤ n) (hf : IsMultilinear f)
    (hW : ∀ x : Fin n → W k R, FreeNonUnitalNonAssocAlgebra.lift R x f = 0)
    (lam : Fin n → ℕ) (L : Finset ℕ) (hL : L ⊆ Finset.range k) :
    ∑ w ∈ f.coeff.support, f.coeff w * ((wc L (tmap lam w) 0 : ℤ) : R) = 0 := by
  by_cases h : ∀ i, lam i ∈ L
  · obtain ⟨g, hg, hcomp⟩ := exists_compress L k hk hL
    let μ : Fin n → Fin k := fun i => ⟨g (lam i), hg _⟩
    have h0 : (FreeNonUnitalNonAssocAlgebra.lift R (fun i => (W.e (μ i) : W k R)) f)
        (⟨0, hk⟩ : Fin k) = 0 := by rw [hW]; rfl
    rw [lift_eq_sum, W.sum_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [W.smul_apply, W.lift_e_apply]
    obtain ⟨x, y, rfl⟩ := hf.exists_mul hn hw
    have e1 : tmap (fun i => ((μ i : Fin k) : ℕ)) (FreeMagma.mul x y)
        = tmap g (FreeMagma.mul (tmap lam x) (tmap lam y)) := by
      show _ = tmap g (tmap lam (FreeMagma.mul x y))
      rw [tmap_tmap]; rfl
    have e2 : wc L (FreeMagma.mul (tmap lam x) (tmap lam y)) 0
        = wc (Finset.range k) (tmap g (FreeMagma.mul (tmap lam x) (tmap lam y))) 0 := by
      apply hcomp
      intro a ha
      have ha' : a ∈ leaves (tmap lam (FreeMagma.mul x y)) := ha
      rw [leaves_tmap, Multiset.mem_map] at ha'
      obtain ⟨i, _, rfl⟩ := ha'
      exact h i
    rw [e1, ← e2]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp h
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨x, y, rfl⟩ := hf.exists_mul hn hw
    have hmem : lam i ∈ leaves (FreeMagma.mul (tmap lam x) (tmap lam y)) := by
      have : lam i ∈ leaves (tmap lam (FreeMagma.mul x y)) := by
        rw [leaves_tmap, hf _ hw]
        exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i))
      exact this
    have hz := wc_eq_zero_of_letter_notMem L (tmap lam x) (tmap lam y) 0 (lam i) hmem hi
    have : wc L (tmap lam (FreeMagma.mul x y)) 0 = 0 := hz
    rw [this]; simp

/-- Exact-image counts are killed by an identity of `W k R`. -/
theorem sum_sc_eq_zero (hk : 0 < k) (hn : 2 ≤ n) (hf : IsMultilinear f)
    (hW : ∀ x : Fin n → W k R, FreeNonUnitalNonAssocAlgebra.lift R x f = 0)
    (lam : Fin n → ℕ) (K : Finset ℕ) (hK : K ⊆ Finset.range k) :
    ∑ w ∈ f.coeff.support, f.coeff w * ((sc (tmap lam w) K 0 : ℤ) : R) = 0 := by
  simp only [sc_eq_alternating_sum, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun L hL => ?_
  have h0 := sum_wc_eq_zero hk hn hf hW lam L ((Finset.mem_powerset.mp hL).trans hK)
  calc ∑ w ∈ f.coeff.support,
        f.coeff w * ((((-1 : ℤ) ^ (K.card - L.card) : ℤ) : R) * ((wc L (tmap lam w) 0 : ℤ) : R))
      = (((-1 : ℤ) ^ (K.card - L.card) : ℤ) : R)
          * ∑ w ∈ f.coeff.support, f.coeff w * ((wc L (tmap lam w) 0 : ℤ) : R) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = 0 := by rw [h0, mul_zero]

/-- The coefficients of every commutativity class sum to zero. -/
theorem classSum_eq_zero [DecidableRel (CommRel (α := Fin n))] (hk : 0 < k) (hn : 2 ≤ n) (hnk : n ≤ k + 1) (hf : IsMultilinear f)
    (hW : ∀ x : Fin n → W k R, FreeNonUnitalNonAssocAlgebra.lift R x f = 0) :
    ∀ T : FreeMagma (Fin n), leaves T = (Finset.univ : Finset (Fin n)).val →
      ∑ w ∈ f.coeff.support with CommRel w T, f.coeff w = 0 := by
  have hcard : ∀ T : FreeMagma (Fin n), leaves T = (Finset.univ : Finset (Fin n)).val →
      ni T + 1 = n := by
    intro T hT
    have := congrArg Multiset.card hT
    rw [card_leaves] at this
    simpa using this
  have hbound : ∀ T : FreeMagma (Fin n), leaves T = (Finset.univ : Finset (Fin n)).val →
      psi n T ≤ n * n ^ n := by
    intro T hT
    have h1 := psi_le (M := n) (by omega) T
    rw [hcard T hT] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by have := hcard T hT; omega))
  intro T hT
  induction hd : n * n ^ n - psi n T using Nat.strong_induction_on generalizing T with
  | _ d ih =>
    have hniT := hcard T hT
    obtain ⟨lam, hlam⟩ := exists_word T (by rw [hT]; exact Finset.univ.nodup) 0 0
    set g : Fin n → Fin n × ℕ := fun i => (i, lam i) with hg
    have hsnd : ∀ w : FreeMagma (Fin n), tmap Prod.snd (tmap g w) = tmap lam w := by
      intro w; rw [tmap_tmap]; rfl
    have hfst : ∀ w : FreeMagma (Fin n), tmap Prod.fst (tmap g w) = w := by
      intro w; rw [tmap_tmap]; exact tmap_id' fun a _ => rfl
    set K := Ico 0 (0 + ni T) with hK
    have hKk : K ⊆ Finset.range k := by
      intro r hr
      rw [hK, Finset.mem_Ico] at hr
      rw [Finset.mem_range]; omega
    have hsum := sum_sc_eq_zero hk hn hf hW lam K hKk
    have hinv : ∀ w w' : FreeMagma (Fin n), CommRel w w' →
        (((sc (tmap lam w) K 0 : ℤ) : R)) = ((sc (tmap lam w') K 0 : ℤ) : R) := by
      intro w w' h; rw [sc_commRel (h.tmap lam)]
    have hsum' := sum_by_class f.coeff.support (fun w => f.coeff w)
      (fun w => (((sc (tmap lam w) K 0 : ℤ) : R))) hinv
    simp only [smul_eq_mul] at hsum'
    rw [hsum] at hsum'
    -- value on the class of `T`
    have hone : ∀ r : FreeMagma (Fin n), CommRel r T → sc (tmap lam r) K 0 = 1 := by
      intro r hr
      rw [sc_commRel (hr.tmap lam), ← hsnd T, hlam]
      exact sc_ann T 0 0 0 (fun _ => rfl) (fun _ => le_rfl)
    -- terms outside the class of `T` vanish
    have hzero : ∀ r ∈ f.coeff.support.image rep, ¬ CommRel r T →
        (∑ w ∈ f.coeff.support with CommRel w r, f.coeff w)
          * ((sc (tmap lam r) K 0 : ℤ) : R) = 0 := by
      intro r hr hrT
      obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hr
      have hleaves : leaves (rep w0) = (Finset.univ : Finset (Fin n)).val :=
        (rep_rel w0).leaves_eq.trans (hf w0 hw0)
      by_cases hz : sc (tmap lam (rep w0)) K 0 = 0
      · rw [hz]; simp
      · have hl : leaves (tmap g (rep w0)) = leaves (ann T 0 0) := by
          rw [← hlam, leaves_tmap, leaves_tmap, hleaves, hT]
        have hs : sc (tmap Prod.snd (tmap g (rep w0))) (Ico 0 (0 + ni T)) 0 ≠ 0 := by
          rw [hsnd]; exact hz
        rcases ann_unique n T 0 0 0 (by omega) (tmap g (rep w0)) hl hs with h | h
        · rw [psi_ann, psi_tmap] at h
          have hb := hbound (rep w0) hleaves
          rw [ih (n * n ^ n - psi n (rep w0)) (by omega) (rep w0) hleaves rfl, zero_mul]
        · exfalso
          apply hrT
          have := h.tmap Prod.fst
          rwa [hfst, tmap_fst_ann] at this
    by_cases hex : ∃ r ∈ f.coeff.support.image rep, CommRel r T
    · obtain ⟨r0, hr0, hr0T⟩ := hex
      have hz' : ∀ r ∈ f.coeff.support.image rep, r ≠ r0 →
          (∑ w ∈ f.coeff.support with CommRel w r, f.coeff w)
            * ((sc (tmap lam r) K 0 : ℤ) : R) = 0 := by
        intro r hr hne
        apply hzero r hr
        intro hrT
        apply hne
        obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp hr0
        rw [← rep_rep w1, ← rep_rep w2]
        exact rep_eq (hrT.trans hr0T.symm)
      have hs1 := Finset.sum_eq_single_of_mem r0 hr0 hz'
      rw [hs1, hone r0 hr0T] at hsum'
      have hfil : (f.coeff.support.filter fun w => CommRel w T)
          = f.coeff.support.filter fun w => CommRel w r0 := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨a, b⟩ => ⟨a, b.trans hr0T.symm⟩, fun ⟨a, b⟩ => ⟨a, b.trans hr0T⟩⟩
      rw [hfil]
      simpa using hsum'.symm
    · refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.mem_filter] at hw
      exact absurd ⟨rep w, Finset.mem_image_of_mem _ hw.1, (rep_rel w).trans hw.2⟩ hex

/-- **Main theorem.**  Let `k ≥ 1` and `n ≤ k + 1`.  A multilinear non-associative polynomial in
`n` variables that vanishes identically on the suffix-sum algebra `W k R` (which is free of rank
`k`) vanishes identically on every commutative non-associative `R`-algebra: it is a consequence
of commutativity. -/
theorem multilinear_identity_of_W (hk : 0 < k) (hnk : n ≤ k + 1) (hf : IsMultilinear f)
    (hW : ∀ x : Fin n → W k R, FreeNonUnitalNonAssocAlgebra.lift R x f = 0)
    {A : Type*} [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (x : Fin n → A) :
    FreeNonUnitalNonAssocAlgebra.lift R x f = 0 := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- at most one variable: every monomial is a single variable
    have hleaf : ∀ w ∈ f.coeff.support, ∃ a, w = FreeMagma.of a := by
      intro w hw
      cases w with
      | of a => exact ⟨a, rfl⟩
      | mul u v =>
        have := congrArg Multiset.card (hf _ hw)
        rw [card_leaves] at this
        simp [ni] at this
        omega
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have halleq : ∀ w ∈ f.coeff.support, ∀ w' ∈ f.coeff.support, w = w' := by
      intro w hw w' hw'
      obtain ⟨a, rfl⟩ := hleaf w hw
      obtain ⟨a', rfl⟩ := hleaf w' hw'
      rw [Subsingleton.elim a a']
    rw [lift_eq_sum]
    rcases f.coeff.support.eq_empty_or_nonempty with he | ⟨w0, hw0⟩
    · rw [he]; simp
    · have hS : f.coeff.support = {w0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hw0, fun w hw => halleq w hw w0 hw0⟩
      obtain ⟨a, rfl⟩ := hleaf w0 hw0
      have h0 : (FreeNonUnitalNonAssocAlgebra.lift R
          (fun _ => (W.e (⟨0, hk⟩ : Fin k) : W k R)) f) (⟨0, hk⟩ : Fin k) = 0 := by
        rw [hW]; rfl
      rw [lift_eq_sum, hS, Finset.sum_singleton, W.smul_apply] at h0
      have h1 : (FreeMagma.lift (fun _ : Fin n => (W.e (⟨0, hk⟩ : Fin k) : W k R))
          (FreeMagma.of a)) (⟨0, hk⟩ : Fin k) = 1 := by
        show (W.e (⟨0, hk⟩ : Fin k) : W k R) ⟨0, hk⟩ = 1
        rw [W.e_apply]; simp
      rw [h1, mul_one] at h0
      rw [hS, Finset.sum_singleton, h0, zero_smul]
  · rw [lift_eq_sum, sum_by_class f.coeff.support (fun w => f.coeff w)
      (fun w => FreeMagma.lift x w) (fun w w' h => h.lift_eq x)]
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hr
    rw [classSum_eq_zero hk hn hnk hf hW (rep w0)
      ((rep_rel w0).leaves_eq.trans (hf w0 hw0)), zero_smul]

end Main

end TruthMines.IdentityFreeDimension
