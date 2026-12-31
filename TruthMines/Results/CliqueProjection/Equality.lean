module

public import TruthMines.Results.CliqueProjection.Coordinates

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {h k u b d : ℕ}
  {F : Word h → Word h → SimpleGraph V} {E : V → V → Prop}
  {T : V → V → Finset (Fin h)} {C : Finset V} {x y z : Word h} {v w : V}

lemma low_edge (fmt : Format F E d T) (hv : v ∈ rest E d C) (he : E v w)
    (eq : ∀ i ∈ lowBits E d C T, z i = x i)
    (a : (F x x).Adj v w) : (F z x).Adj v w := by
  have hn : w ∈ near E v := mem_filter.mpr ⟨mem_univ _, he⟩
  have pos := card_pos.mpr (show (near E v).Nonempty from ⟨_, hn⟩)
  have nd := light hv
  apply (fmt _ _ he (by omega) x x z a).mpr
  exact fun i hi => eq i (mem_biUnion.mpr ⟨_, hv, mem_biUnion.mpr ⟨_, hn, hi⟩⟩)

omit [Fintype V] in
/-- A mixed word preserves a clique. Low incidences see x. High-high
positions see an accepted test at y, which agrees with x on its pins. -/
lemma high_edge (fmt : Format F E d T) (sep : Separated F E)
    (he : E v w) (hx : (F x x).Adj v w) (hy : (F y y).Adj v w)
    (hz : ∀ i, z i = x i ∨ z i = y i) (h1 : d = 1 → z = y) :
    (F z x).Adj v w := by
  have ay := sep.2.1 v w he y y x hy
  by_cases hd : d = 1
  · rwa [h1 hd]
  apply (fmt v w he hd x x z hx).mpr
  intro i hi
  exact (hz i).elim id fun e => e.trans ((fmt v w he hd x x y hx).mp ay i hi)

lemma identical (fmt : Format F E d T) (sep : Separated F E)
    (test : ∀ a b, ¬(F a b).CliqueFree k ↔ a = b)
    {D : Finset V} (cx : (F x x).IsNClique k C) (cy : (F y y).IsNClique k D)
    (same : signature E d C = signature E d D) :
    ∀ i ∉ lowBits E d C T, y i = x i := by
  let B := lowBits E d C T
  let z : Word h := fun i => if i ∈ B then x i else y i
  have hx : ∀ i ∈ B, z i = x i := fun i hi => ite_eq_left hi
  have hz : ∀ i, z i = x i ∨ z i = y i := by
    intro i
    by_cases hi : i ∈ B
    · exact Or.inl (hx i hi)
    · exact Or.inr (ite_eq_right hi)
  have h1 : d = 1 → z = y := by
    intro h1
    funext i
    apply ite_eq_right
    intro e
    obtain ⟨v, hv, m⟩ := mem_biUnion.mp e
    obtain ⟨w, hw, _⟩ := mem_biUnion.mp m
    have hn := card_pos.mpr (show (near E v).Nonempty from ⟨_, hw⟩)
    have l := light hv
    omega
  have cl : (F z x).IsNClique k C := by
    refine ⟨?_, cx.card_eq⟩
    intro v hv w hw ne
    have ax := cx.isClique hv hw ne
    by_cases he : E v w
    · by_cases sv : v ∈ signature E d C
      · by_cases sw : w ∈ signature E d C
        · rw [same] at sv sw
          have ay := cy.isClique (mem_inter.mp sv).1 (mem_inter.mp sw).1 ne
          exact high_edge fmt sep he ax ay hz h1
        · exact (low_edge fmt (mem_sdiff.mpr ⟨hw, sw⟩) (sep.1 v w he) hx ax.symm).symm
      · exact low_edge fmt (mem_sdiff.mpr ⟨hv, sv⟩) he hx ax
    · exact sep.2.2 _ _ he x x z ax
  have t := (test z x).mp fun hf => hf C cl
  intro i hi
  exact (ite_eq_right hi : z i = y i).symm.trans (congrFun t i)


lemma total_high (E : V → V → Prop) (d : ℕ) :
    (high E d).card * d ≤ incidence E := by
  calc
    _ = ∑ _v ∈ high E d, d := by simp
    _ ≤ ∑ v ∈ high E d, (near E v).card :=
      sum_le_sum (fun _ hv => (mem_filter.mp hv).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma eq_bound : Claim.equalityBound := by
  intro V inst h k u b d F E hk hu hh hd hm sep hcu test
  obtain ⟨T, ht, fmt⟩ := choose_format hcu
  have wit : ∀ x, ∃ C, (F x x).IsNClique k C := by
    intro x
    obtain ⟨C, hC⟩ := not_forall.mp ((test x x).mpr rfl)
    exact ⟨_, not_not.mp hC⟩
  choose c hc using wit
  let f := fun x => signature E d (c x)
  have width : ∀ x, (f x).card ≤ k := fun x =>
    (card_le_card inter_subset_left).trans_eq (hc x).card_eq
  have cap : ∀ S : Finset V, (univ.filter (fun x => f x = S)).card ≤
      (2 ^ (u - 1)) ^ (k - S.card) := by
    intro S
    rcases (univ.filter (fun x => f x = S)).eq_empty_or_nonempty with e | ⟨x,hx⟩
    · simp [e]
    refine le_trans (fix_count _ x (lowBits E d (c x) T) ?_) ?_
    · intro y hy
      exact identical fmt sep test (hc x) (hc y)
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · rw [← pow_mul, ← (mem_filter.mp hx).2]
      exact Nat.pow_le_pow_right (by decide) (budget T ht (hc x).card_eq hm)
  have hhigh := many_high (high E d) f hk hu hh (fun _ => inter_subset_right) width cap
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhigh hd) (total_high E d)

end TruthMines.Results.CliqueProjection
