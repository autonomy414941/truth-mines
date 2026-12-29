module

public import TruthMines.Results.MetricVoting.Five.Extreme
import TruthMines.Results.MetricVoting.Four.Alternatives
import TruthMines.Results.MetricVoting.SingletonWitness

/-!
# Five voter types suffice to demonstrate failure

Fix a separating mixture of rows. Apply sparse separation to the ballots
themselves, then round the new ballot weights while preserving all five
strict column inequalities.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

private theorem positive {f : C → ℝ} (hf : ∀ j, 0 < f j) (p : Lottery C) :
    0 < ∑ j, p.prob j * f j := by
  obtain ⟨k,_,hk⟩ := univ.exists_min_image f univ_nonempty
  have he : f k = ∑ j, p.prob j * f k := by rw [← sum_mul,p.total,one_mul]
  exact ((hf k).trans_eq he).trans_le (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hk j hj) (p.nonneg j))

variable {V : Type} [Fintype V] {P : V → C → ℕ} {L : ℝ}

theorem conflict {s : Finset (C → ℝ)} {w : (C → ℝ) → ℝ} (hw : ∀ x ∈ s, 0 < w x)
    (hc : ∀ j, 0 < ∑ x ∈ s, w x * score L P x j)
    (p : Lottery C) (hp : ∀ x ∈ s, Pass L P p x) : False := by
  have hh := positive hc p
  simp only [mul_sum,mul_left_comm (p.prob _) (w _)] at hh
  rw [sum_comm] at hh
  refine hh.not_ge (sum_nonpos fun x hx => ?_)
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (hw x hx).le (hp x hx)

private theorem ballot_weights (A : V → C → ℝ) (hc : ∀ j, 0 < ∑ v, A v j) :
    ∃ (t : Finset V) (n : ↥t → ℕ), t.card ≤ 5 ∧
      ∀ j, 0 < ∑ v : ↥t, (n v : ℝ) * A v j := by
  classical
  have hn : ¬ ∃ p : Lottery C, ∀ v ∈ univ, ∑ j, p.prob j * A v j ≤ 0 := by
    rintro ⟨p,hp⟩
    have hh := positive hc p
    simp only [mul_sum] at hh
    rw [sum_comm] at hh
    exact hh.not_ge (sum_nonpos hp)
  obtain ⟨t,z,_,ht,hz,hcol⟩ := Four.sparse_alternative A univ hn
  have hex : ∃ n : ↥t → ℕ, ∀ j, 0 < ∑ v : ↥t, (n v : ℝ) * A v j := by
    by_contra! h
    obtain ⟨j,hj⟩ := SingletonWitness.real_weights (fun v : ↥t => A v) h
      (fun v => z v) (fun v => (hz v v.property).le)
    have hpos := hcol j
    rw [sum_subtype (p := fun v => v ∈ t) (F := inferInstance) t (fun _ => Iff.rfl)] at hpos
    exact hpos.not_ge hj
  obtain ⟨n,hn⟩ := hex
  exact ⟨t,n,by simpa [C,TwoLevel.Names] using ht,hn⟩

theorem of_small_profiles
    (small : ∀ (T : Type) [Fintype T] [Nonempty T] (Q : T → C → ℕ),
      Valid Q → (univ.image Q).card ≤ 5 → Feasible L Q)
    (hP : Valid P) : Feasible L P := by
  classical
  by_contra hf
  obtain ⟨s,w,_,hs,hw,hcol⟩ := separate hf
  let A (v : V) (j : C) := ∑ x ∈ s, w x * entry L (P v) x j
  have hc : ∀ j, 0 < ∑ v, A v j := by
    intro j
    unfold A
    rw [sum_comm]
    simpa only [score,mul_sum] using hcol j
  obtain ⟨t,n,ht,hn⟩ := ballot_weights A hc
  let T := Σ v : ↥t, Fin (n v)
  let Q (v : T) := P v.1.val
  have hc' (j) : 0 < ∑ x ∈ s, w x * score L Q x j := by
    simp only [score,mul_sum]
    rw [sum_comm]
    change 0 < ∑ v : Σ u : ↥t, Fin (n u), A v.1 j
    simpa only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hn j
  have hne : Nonempty T := by
    by_contra! h
    have hh := hc' (.inl 0)
    simp [score] at hh
  have hq : (univ.image Q).card ≤ 5 := by
    refine le_trans (b := (t.image P).card) (card_le_card ?_) (card_image_le.trans ht)
    intro r hr
    obtain ⟨v,_,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨v.1,v.1.property,rfl⟩
  obtain ⟨p,hp⟩ := small T Q (fun v => hP _) hq
  exact conflict hw hc' p fun x hx => hp x (hs x hx).1.1 (hs x hx).1.2.1

end TruthMines.MetricVoting.Five
