import TruthMines.CubicSurfaces.Scales

/-! # Generic sets in a common class at many distinct primes -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {α : Type} {s : Finset α} {π : α → Plane} {d X l n C : ℕ} {u : α → Label}

def Close (X l : ℕ) (u : α → Label) (s : Finset α) (t : Finset ℕ) :=
  ∀ p ∈ t, p.Prime ∧ X^l < p ∧ p ≤ X^(l+1) ∧
    ∀ x ∈ s, ¬ (p : ℤ) ∣ (u x).guard ∧ ∀ y ∈ s, (p : ℤ) ∣ (u x).det (u y)

theorem iterate_sieve (hu : Good X C u s) (hπ : Set.InjOn π s)
    (hl : budget n ≤ l) (hC : 64*(C+1) ≤ X) (hd : 2*(2*d+1)^2 ≤ X)
    (hsize : X ^ stock l n ≤ #s)
    (hs : Sparse π d s (X ^ budget n))
    (hpr : 4*X^l ≤ (X^(l+1)).primeCounting)
    (b : Finset ℕ) (hb : #b+n ≤ X^l) :
    ∃ (v : Finset α) (t : Finset ℕ), v ⊆ s ∧ 0 < #v ∧ Sparse π d v X ∧
      #t = n ∧ (∀ p ∈ t, p ∉ b) ∧ Close X l u v t := by
  induction n generalizing s b with
  | zero =>
    have hx : 0 < X := by omega
    exact ⟨s,∅,Subset.rfl,lt_of_lt_of_le (by positivity) hsize,by simpa [budget] using hs,
      rfl,by simp,by simp [Close]⟩
  | succ n ih =>
    obtain ⟨t,ht,ht'⟩ := fresh_primes hpr b (by omega)
    obtain ⟨⟨p,i⟩,hp,hq,hr⟩ := sieve_step hu hπ hl hC hd hsize hs t ht
      (fun p h => ⟨(ht' p h).1,(ht' p h).2.1,(ht' p h).2.2.1⟩)
    let w := s.filter fun x => (u x).admits (p,i)
    have hw : w ⊆ s := filter_subset _ _
    have hl' : budget n ≤ l := by simp only [budget] at hl; omega
    have hb' : #(insert p b)+n ≤ X^l := by
      have := card_insert_le p b
      omega
    obtain ⟨v,z,hv,hv',hs',hz,hz',hc⟩ := ih (hu.mono hw) (hπ.mono hw) hl'
      hq hr (insert p b) hb'
    have hpn : p ∉ z := fun h => hz' p h (mem_insert_self _ _)
    refine ⟨v,insert p z,hv.trans hw,hv',hs',by rw [card_insert_of_notMem hpn,hz],?_,?_⟩
    · intro q h
      rcases mem_insert.mp h with rfl|e
      · exact (ht' _ hp).2.2.2
      · exact fun h => hz' _ e (mem_insert_of_mem h)
    intro q h
    rcases mem_insert.mp h with rfl|e
    · obtain ⟨hp',hp₁,hp₂,_⟩ := ht' _ hp
      refine ⟨hp',hp₁,hp₂, fun x hx => ?_⟩
      have he := (mem_filter.mp (hv hx)).2
      exact ⟨he.1,fun y hy => Label.admits_det hp' he (mem_filter.mp (hv hy)).2⟩
    exact hc q e

end CubicSurfaces
