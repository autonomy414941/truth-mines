module

public import TruthMines.Results.SevenQuadratics.Triples

/-! Lower bound for the triple sumset of the lifted parameters. -/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K H M : ℕ} [NeZero q] {Q : Form} {E : Finset (Param (ZMod q))}

def tripleSum (E : Finset (Param (ZMod q))) : Finset (Mat (ZMod q)) :=
  E.image liftPair + E.image liftPair + E.image liftPair

def sig (p : Triple (ZMod q)) :=
  (p.1.1, p.2.1.1, p.2.2.1, liftPair p.1 + liftPair p.2.1 + liftPair p.2.2)

def diff (p w : Param (ZMod q)) : Param (ZMod q) := (p.1, p.2 - w.2)
def deltas (b : Triple (ZMod q) × Triple (ZMod q)) : Triple (ZMod q) :=
  (diff b.1.1 b.2.1, diff b.1.2.1 b.2.2.1, diff b.1.2.2 b.2.2.2)

omit [NeZero q] in
lemma diff_obs (hg : ∀ p ∈ E, Q.good p) {p w : Param (ZMod q)}
    (hp : p ∈ E) (hw : w ∈ E) (he : p.1 = w.1) :
    Allowed Q (fun i ↦ E.image (Q.obs i) - E.image (Q.obs i)) (diff p w) := by
  refine ⟨⟨(hg p hp).1, (hg p hp).2.sub (hg w hw).2⟩, fun i ↦ ?_⟩
  apply mem_sub.mpr
  refine ⟨_, mem_image_of_mem _ hp, _, mem_image_of_mem _ hw, ?_⟩
  change Q.obs i p - Q.obs i w = Q.obs i (p.1, p.2 - w.2)
  rw [obs_sub]
  congr 1
  rw [he]

omit [NeZero q] in
lemma diff_vanish (p w : Triple (ZMod q)) (he : sig p = sig w) :
    Vanishes (diff p.1 w.1) (diff p.2.1 w.2.1) (diff p.2.2 w.2.2) := by
  simp only [sig, Prod.mk.injEq] at he
  have he1 := congrArg Prod.fst he.2.2.2
  have he2 := congrArg Prod.snd he.2.2.2
  simp only [liftPair, Prod.fst_add, Prod.snd_add, ← he.1, ← he.2.1, ← he.2.2.1] at he1 he2
  simp only [Vanishes, diff, smul_sub]
  constructor
  · rw [sub_add_sub_comm, sub_add_sub_comm, he1, sub_self]
  · rw [sub_add_sub_comm, sub_add_sub_comm, he2, sub_self]

omit [NeZero q] in
lemma diff_fiber (hM : Capped E M) {u : Finset (Triple (ZMod q) × Triple (ZMod q))}
    (hu : u ⊆ collisions (spacedTriples E H) sig) (d : Triple (ZMod q))
    (he : ∀ b ∈ u, deltas b = d) : #u ≤ M ^ 3 := by
  refine le_trans ?_ (hM.triples d.1.1 d.2.1.1 d.2.2.1)
  apply count_inj Prod.fst
  · intro b hb
    have hh := he b hb
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp (mem_filter.mp (hu hb)).1).1).1,
      congrArg (fun z ↦ z.1.1) hh, congrArg (fun z ↦ z.2.1.1) hh,
      congrArg (fun z ↦ z.2.2.1) hh⟩
  intro b hb c hc hbc
  have h1 := (mem_filter.mp (hu hb)).2
  have h2 := (mem_filter.mp (hu hc)).2
  have h3 := (he b hb).trans (he c hc).symm
  rw [hbc] at h1
  have h4 := h1.symm.trans h2
  simp only [deltas, diff, hbc, Prod.mk.injEq, sub_right_inj, true_and] at h3
  simp only [sig, Prod.mk.injEq] at h4
  exact Prod.ext hbc (Prod.ext (Prod.ext h4.1 h3.1)
    (Prod.ext (Prod.ext h4.2.1 h3.2.1) (Prod.ext h4.2.2.1 h3.2.2)))

lemma collision_bound (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p) (hM : Capped E M)
    (hS : ∀ i, Thin (E.image (Q.obs i) - E.image (Q.obs i)) K) :
    #(collisions (spacedTriples E H) sig) ≤
      M ^ 3 * (H ^ 8 * (Q.height * K ^ 3) ^ 2 * (K * Q.height * #q.divisors) ^ 2 * q ^ 3) := by
  let C := collisions (spacedTriples E H) sig
  let U := C.image deltas
  let S := fun i ↦ E.image (Q.obs i) - E.image (Q.obs i)
  have hc : #C ≤ M ^ 3 * #U :=
    count deltas (fun _ hb ↦ mem_image_of_mem _ hb)
      (fun d _ _ hu he ↦ diff_fiber hM hu d he)
  have h (p) (hp : p ∈ U) :
      Allowed Q S p.1 ∧ Allowed Q S p.2.1 ∧ Allowed Q S p.2.2 ∧
      Spaced H p.1.1 p.2.1.1 p.2.2.1 ∧ Vanishes p.1 p.2.1 p.2.2 := by
    obtain ⟨⟨b,c⟩,hbc,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,he⟩ := mem_filter.mp hbc
    obtain ⟨hb,hc'⟩ := mem_product.mp hu
    obtain ⟨ht,hs⟩ := mem_filter.mp hb
    obtain ⟨hb1,hb2,hb3⟩ := mem_triples.mp ht
    obtain ⟨hc1,hc2,hc3⟩ := mem_triples.mp (mem_filter.mp hc').1
    have hv := diff_vanish b c he
    change sig b = sig c at he
    simp only [sig, Prod.mk.injEq] at he
    exact ⟨diff_obs hg hb1 hc1 he.1, diff_obs hg hb2 hc2 he.2.1, diff_obs hg hb3 hc3 he.2.2.1,
      hs, hv⟩
  exact hc.trans (Nat.mul_le_mul_left _ (count_directions hQ hS
    (fun p hp ↦ (h p hp).1) (fun p hp ↦ (h p hp).2.1) (fun p hp ↦ (h p hp).2.2.1)
    (fun p hp ↦ (h p hp).2.2.2.1) (fun p hp ↦ (h p hp).2.2.2.2)))

lemma triple_lower (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hk : Q.height ≤ K) (ht : #q.divisors ≤ K)
    (hM : Capped E (K*q)) (he : q ^ 2 ≤ K * #E)
    (hS : ∀ i, Thin (E.image (Q.obs i) - E.image (Q.obs i)) K) :
    q ^ 3 ≤ K ^ 73 * #(tripleSum E) := by
  have h2 : 2 ≤ K := (height_two Q).trans hk
  let U := spacedTriples E (K^6)
  have hu : #E ^ 3 ≤ 2 * #U := by
    apply many_spaced hM (by positivity)
    have h6 : 6 ≤ K ^ 3 := (by decide : 6 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left h2 3)
    calc
      _ ≤ K ^ 3 * (K*q) * (q*K) := by gcongr
      _ = K ^ 5 * q ^ 2 := by ring
      _ ≤ K ^ 5 * (K * #E) := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  have hc : #(collisions U sig) ≤ K ^ 65 * q ^ 6 := by
    refine (collision_bound (H := K ^ 6) hQ hg hM hS).trans ?_
    calc
      _ ≤ (K*q)^3 * ((K^6)^8 * (K * K^3)^2 * (K*K*K)^2 * q^3) := by gcongr
      _ = _ := by ring
  have hs : #U ^ 2 ≤ q ^ 3 * #(tripleSum E) * #(collisions U sig) := by
    let R := (univ : Finset (ZMod q))
    let T := R ×ˢ R ×ˢ R ×ˢ tripleSum E
    have hmap (p) (hp : p ∈ U) : sig p ∈ T := by
      obtain ⟨h1,h2',h3⟩ := mem_triples.mp (mem_filter.mp hp).1
      simp only [T, R, sig, mem_product, mem_univ, true_and]
      exact add_mem_add (add_mem_add (mem_image_of_mem _ h1) (mem_image_of_mem _ h2'))
        (mem_image_of_mem _ h3)
    have hh : #T = q ^ 3 * #(tripleSum E) := by
      simp only [T, R, card_product, card_univ, ZMod.card]
      ring
    rw [← hh]
    exact collision_cs sig hmap
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos q) 9)
  calc
    q ^ 3 * q ^ 9 = (q ^ 2) ^ 6 := by ring
    _ ≤ (K * #E) ^ 6 := Nat.pow_le_pow_left he _
    _ = K ^ 6 * (#E ^ 3) ^ 2 := by ring
    _ ≤ K ^ 6 * (K * #U) ^ 2 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _ h2)) _)
    _ = K ^ 8 * #U ^ 2 := by ring
    _ ≤ K ^ 8 * (q ^ 3 * #(tripleSum E) * (K ^ 65 * q ^ 6)) :=
      Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hc))
    _ = _ := by ring

end TruthMines.Results.SevenQuadratics
