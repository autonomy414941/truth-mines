module

public import TruthMines.Results.JacobianIntermediate.Force
public import TruthMines.Results.JacobianIntermediate.Normalize
public import TruthMines.Results.JacobianIntermediate.Closed

/-!
# No enlargement for a reduced degree ratio
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {l i : ℕ} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}

variable [CharZero K] [IsAlgClosed K]

/-- Eliminate the entire denominator without factoring it over K(P). -/
theorem Presentation.excluded (h : Presentation P Q F G A B d)
    (hj : IsPlanarKellerPair P Q) (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G)
    (hw : ∀ L : Pole P Q, L.wt F≠L.wt G) {L : Pole P Q} (hl : L.wt G<L.wt F) : False := by
  obtain ⟨Z,hz,hh⟩ := h.bounded_terms hj hf hg hr hw
  obtain ⟨_,k,hk⟩ := leading_exists h.denominator
  have hb : B k≠0 := by
    intro e
    apply hk.nonzero
    rw [e,Polynomial.coeff_zero]
  have hu (i : ℕ) (hi : i≤d) (hn : B i≠0) : i=k := only_one hf hg hz
    (h.tangent_ne hj hf hg) hi hk.le (hh i hi hn) (hh k hk.le hb)
  have hd := h.at_infinity (L:=L) hf hg hl
  have hk' : k<d := hk.le.lt_of_ne (fun e => hb (by rw [e,hd]))
  have he : form P B d F G=Polynomial.aeval P (B k)*F^k*G^(d-k) := by
    rw [form,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.le))]
    intro i hi hne
    have hz' : B i=0 := by
      by_contra hn
      exact hne (hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn)
    rw [hz',map_zero,zero_mul,zero_mul]
  have ht := Nat.add_sub_of_le hk.le
  refine over_closed hj hf hg (Nat.sub_pos_of_lt hk') (m:=k) (by rw [ht];exact h.degree) hb
    (A:=A) ?_ ?_ ?_
  · rw [ht]
    exact h.top.resolve_right (fun hn => hn hd)
  · exact fun hp => h.bottom.resolve_right (fun hn => hp.ne (hu 0 (Nat.zero_le d) hn))
  rw [ht,h.equation,he]
  ring

theorem nondividing (hj : IsPlanarKellerPair P Q) (ht : ¬P.totalDegree ∣ Q.totalDegree)
    (h : Larger P Q x) : False := by
  obtain ⟨y,hy,hw,L,hl⟩ := normalize hj ht h
  obtain ⟨F,G,hf,hg,hr,he⟩ := fraction hy.ne
  obtain ⟨A,B,d,h'⟩ := presentation L.lens hy hg he
  rw [L.order_eq hf hg he] at hl
  apply h'.excluded (L:=L) hj hf hg hr _ (sub_pos.mp hl)
  intro M
  have hM := hw M
  rw [M.order_eq hf hg he] at hM
  exact sub_ne_zero.mp hM

end
end TruthMines.JacobianIntermediate
