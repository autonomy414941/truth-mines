import TruthMines.AbcCounting.Transfer

/-!
# Signed and ordered counts

Mazur's problem uses ordered signed triples with zero sum. Passing to
positive addends costs at most six choices, the global sign and the
position of the largest term. Throughout, gcd one for the first two
entries is equivalent to primitivity since their sum is minus the third.
-/

open Real Finset TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace AbcCounting

abbrev Signed := ℤ × ℤ × ℤ

def Solution (u : Signed) : Prop :=
  u.1 + u.2.1 + u.2.2 = 0 ∧ u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.2 ≠ 0

def Primitive (u : Signed) : Prop :=
  Solution u ∧ Nat.Coprime u.1.natAbs u.2.1.natAbs

def peak (u : Signed) : ℕ := max u.1.natAbs (max u.2.1.natAbs u.2.2.natAbs)

def productRad (u : Signed) : ℕ := ABC.radical (u.1.natAbs * u.2.1.natAbs * u.2.2.natAbs)

def unsigned (u : Signed) : RawTriple :=
  let a := u.1.natAbs
  let b := u.2.1.natAbs
  let c := u.2.2.natAbs
  if a + b = c then (a,b,c) else if b + c = a then (b,c,a) else (a,c,b)

lemma magnitude_pos {u : Signed} (hu : Solution u) :
    0 < u.1.natAbs ∧ 0 < u.2.1.natAbs ∧ 0 < u.2.2.natAbs :=
  ⟨Int.natAbs_pos.mpr hu.2.1, Int.natAbs_pos.mpr hu.2.2.1, Int.natAbs_pos.mpr hu.2.2.2⟩

lemma peak_pos {u : Signed} (hu : Solution u) : 0 < peak u :=
  (magnitude_pos hu).1.trans_le (le_max_left _ _)

lemma unsigned_height {u : Signed} (hu : Solution u) : (unsigned u).2.2 = peak u := by
  obtain ⟨h,_,_,_⟩ := hu
  simp only [unsigned, peak]
  split_ifs <;> dsimp <;> omega

lemma unsigned_rad (u : Signed) : rad (unsigned u) = productRad u := by
  simp only [unsigned, rad, productRad]
  split_ifs <;> dsimp <;> congr 1 <;> ac_rfl

lemma unsigned_ok {u : Signed} (hu : Primitive u) : Admissible (unsigned u) := by
  obtain ⟨ha,hb,hc⟩ := magnitude_pos hu.1
  obtain ⟨⟨h,_,_,_⟩,hp⟩ := hu
  simp only [unsigned]
  split_ifs with h₁ h₂
  · exact ⟨ha,hb,h₁,hp⟩
  · refine ⟨hb,hc,h₂,?_⟩
    have hp' := hp.symm
    rw [← h₂, Nat.coprime_self_add_right] at hp'
    exact hp'
  · have h₃ : u.1.natAbs + u.2.2.natAbs = u.2.1.natAbs := by omega
    rw [← h₃, Nat.coprime_self_add_right] at hp
    exact ⟨ha,hc,h₃,hp⟩

private def lifts (t : RawTriple) : Finset Signed :=
  let a : ℤ := t.1
  let b : ℤ := t.2.1
  let c : ℤ := t.2.2
  {(a,b,-c), (-a,-b,c), (-c,a,b), (c,-a,-b), (a,-c,b), (-a,c,-b)}

private lemma mem_lifts {u : Signed} (hu : Solution u) : u ∈ lifts (unsigned u) := by
  rcases u with ⟨x,y,z⟩
  simp only [Solution] at hu
  simp only [unsigned, lifts, mem_insert, mem_singleton, Prod.mk.injEq]
  split_ifs <;> dsimp
  · rcases le_total 0 x with hx | hx
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · refine Or.inr (Or.inr ?_)
    rcases le_total 0 y with hy | hy
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rcases le_total 0 x with hx | hx
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private lemma card_lifts (t : RawTriple) : #(lifts t) ≤ 6 := by
  unfold lifts
  dsimp
  exact card_le_six

lemma signed_card (s : Finset Signed) (hs : ∀ u ∈ s, Solution u) :
    #s ≤ 6 * #(s.image unsigned) := by
  have h : s ⊆ (s.image unsigned).biUnion lifts := fun u hu =>
    mem_biUnion.mpr ⟨unsigned u, mem_image_of_mem _ hu, mem_lifts (hs u hu)⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun t _ => card_lifts t

def SignedBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X A : ℝ, 1 ≤ X → 0 < A →
    ∀ s : Finset Signed, (∀ t ∈ s, Primitive t ∧ (peak t : ℝ) ≤ X ∧
      (productRad t : ℝ) ≤ A * peak t) →
    (#s : ℝ) ≤ C * X ^ ε * A

theorem RatioBound.signed {ε : ℝ} (hu : RatioBound ε) : SignedBound ε := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨6 * C,by positivity,?_⟩
  intro X A hX hA s hs
  have hb := h X A hX hA (s.image unsigned) (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb,hc⟩ := hs i hi
    rw [unsigned_height ha.1, unsigned_rad]
    exact ⟨unsigned_ok ha,hb,hc⟩)
  have hc : (#s : ℝ) ≤ 6 * (#(s.image unsigned) : ℝ) := by
    exact_mod_cast signed_card s (fun i hi => (hs i hi).1.1)
  exact hc.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

end AbcCounting
