module

public import TruthMines.Results.SubcubicSynchronization.Weights

/-!
# Approximating a mean on a bounded number of labels

Apply support elimination to the additive table. Applying the same
estimate to complementary costs gives the other direction, possibly
with a different word.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {F : Finset Q} {q r C : ℕ} {g : Q → ℕ}

lemma low (G : Permutes A) (hc : A.IsStronglyConnected)
    (hq : 0 < q) (hr : 0 < r) (hC : 0 < C) (hn : cut r C q ≤ Fintype.card Q)
    (hF : #F ≤ r) (hg : ∀ x, g x ≤ C) :
    ∃ w, q * w.length ≤ Fintype.card Q ^ 2 ∧
      Fintype.card Q * (∑ x ∈ A.image F w, g x) ≤
        #F * (∑ x, g x) + Fintype.card Q * (2^r)^2 := by
  let n := Fintype.card Q
  let K := 2^r
  let D := saving r q
  let B := C*r
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < D := by unfold D saving; positivity
  have hb : 0 < B := Nat.mul_pos hC hr
  have hp : 2^#F ≤ K := Nat.pow_le_pow_right (by decide) hF
  obtain ⟨a,ha,hl,hgap⟩ := gap A F r K B D hp
  obtain ⟨t,s,H⟩ := groups G hc hF ha hgap
  have hu : finalSize K B D (B*a) K ≤ step r K B D a := Nat.le_add_left _ _
  have hw : D*finalSize K B D (B*a) K ≤ n :=
    (Nat.mul_le_mul_left _ (hu.trans hl)).trans hn
  have hs : #s ≤ K := (card_le_card H.within).trans ((card_powerset F).le.trans hp)
  have H' := WeightedCosts.weighted_costs H G hc g hg hF
  rw [show C*r*(Fintype.card Q*a) = n*(B*a) from by change B*(n*a)=_; ring] at H'
  let L := K*window n D
  have htime : q*L ≤ n^2 := by
    have hu : window n D * (3*K*q) ≤ 3*n^2 := Nat.div_mul_le_self (3*n^2) D
    unfold L
    linarith only [hu]
  let R : Set ℕ := {b | ∃ w, w.length ≤ L ∧ ∑ x ∈ A.image F w, g x = b}
  obtain ⟨w,hw',he⟩ := Nat.sInf_mem (show R.Nonempty from ⟨_,[],Nat.zero_le _,rfl⟩)
  let m := ∑ x ∈ A.image F w, g x
  have ht : Floor A s (charges t g) L m := by
    intro v hv
    rw [WeightedCosts.total_charges H G]
    exact Nat.cast_le.mpr (he.trans_le (Nat.sInf_le (show _ ∈ R from ⟨v,hv,rfl⟩)))
  have hle : m ≤ B := weight_le _ hg _ ((G.card F w).le.trans hF)
  have hh := floor_le G hk hb hd (Nat.mul_pos hb ha) hw (Nat.mul_le_mul_left n hu)
    hs le_rfl H' H.family (nonneg_credits t g) (Nat.cast_le.mpr hle) ht
  rw [WeightedCosts.total_credits H] at hh
  refine ⟨w,(Nat.mul_le_mul_left _ hw').trans htime,?_⟩
  have hn' : (0:ℚ) < n := by exact_mod_cast Fintype.card_pos
  have hh' : (m:ℚ) ≤ (#F:ℚ)*(↑(∑ x, g x):ℚ)/n + (K:ℚ)^2 :=
    hh.trans (add_le_add le_rfl (by rw [sq]; gcongr))
  rw [← sub_le_iff_le_add,le_div_iff₀ hn'] at hh'
  have hu' : (n:ℚ)*m ≤ (#F:ℚ)*(↑(∑ x, g x):ℚ) + n*(K:ℚ)^2 := by linarith only [hh']
  exact_mod_cast hu'

lemma high (G : Permutes A) (hc : A.IsStronglyConnected)
    (hq : 0 < q) (hr : 0 < r) (hC : 0 < C) (hn : cut r C q ≤ Fintype.card Q)
    (hF : #F ≤ r) (hg : ∀ x, g x ≤ C) :
    ∃ w, q * w.length ≤ Fintype.card Q ^ 2 ∧
      #F * (∑ x, g x) ≤ Fintype.card Q * (∑ x ∈ A.image F w, g x) +
        Fintype.card Q * (2^r)^2 := by
  let f := fun x => C - g x
  have he (V : Finset Q) : (∑ x ∈ V, f x) + (∑ x ∈ V, g x) = #V*C := by
    rw [← sum_add_distrib]
    simp only [f,Nat.sub_add_cancel (hg _),sum_const,nsmul_eq_mul,Nat.cast_id]
  obtain ⟨w,hw,hl⟩ := low G hc hq hr hC hn hF (fun x => Nat.sub_le C (g x))
  refine ⟨w,hw,?_⟩
  have hs := he univ
  have hh := he (A.image F w)
  rw [G.card] at hh
  rw [card_univ] at hs
  unfold f at *
  linarith only [hl,congrArg (fun t => #F*t) hs,congrArg (fun t => Fintype.card Q*t) hh]

end TruthMines.Results.SubcubicSynchronization
