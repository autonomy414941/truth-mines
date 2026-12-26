module

public import TruthMines.Results.CyclicCover.Counting
public import TruthMines.Results.CyclicCover.Zeros

/-! A coordinate subspace in the split zero locus. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
open scoped Classical
noncomputable section

variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field E] [Fintype E] [Algebra F E] {s n L : ℕ}

def initial (n : ℕ) (_ : Fin s) (v : Fin L) : Finset (Fin L) :=
  {j | j.val < weight n v}

theorem initial_cost (hp : L = s*n) (hs : 2 ≤ s) :
    cost (initial n (s := s) (L := L)) = L*(2*n+1) := by
  have hn : 2*n ≤ L := hp ▸ Nat.mul_le_mul_right _ hs
  have hc (i : Fin s) (v : Fin L) : #(initial n i v) = weight n v := by
    have hl : weight n v ≤ L := (Nat.sub_le _ _).trans hn
    let e : {j : Fin L // j.val < weight n v} ≃ Fin (weight n v) :=
      ⟨fun j => ⟨j.val.val,j.property⟩, fun j => ⟨⟨j.val,j.isLt.trans_le hl⟩,j.isLt⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [initial, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  simp only [cost,hc,fractional_cost hn,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← mul_assoc,hp]

omit [Fintype E] in
theorem realize (hL : finrank F K = L) (b : Basis (Fin L) F K) (φ : K →ₐ[F] E)
    (u : {x : Fin s → Input L → E // fixedZero (initial n) x}) :
    ∃ x : Fin s → Input L → E,
      (∀ o, contract (extend E (tensor s n b)) x o = 0) ∧
        ∀ i v (t : Fin L), orbit b φ (fun j => x i (v,j)) t.val = u.val i (v,t) := by
  let e := Equiv.ofBijective _ (orbit_bijective hL b φ)
  let x (i : Fin s) (j : Input L) := e.symm (fun t => u.val i (j.1,t)) j.2
  have he (i : Fin s) (v t : Fin L) :
      orbit b φ (fun j => x i (v,j)) t.val = u.val i (v,t) :=
    congrFun (e.apply_symm_apply (fun t => u.val i (v,t))) t
  have hx : ∀ o, contract (extend E (tensor s n b)) x o = 0 := by
    refine zero_of_prefix hL b φ _ (fun i v t ht => ?_)
    rw [he]
    exact u.property i v t (mem_filter.mpr ⟨mem_univ _,ht⟩)
  exact ⟨x,hx,he⟩

theorem split_count (E : Type) [Field E] [Fintype E] [Algebra F E]
    (hL : finrank F K = L) (b : Basis (Fin L) F K) (hp : L = s*n) (hs : 2 ≤ s)
    (hm : L ∣ finrank F E) :
    Fintype.card E ^ (s*L^2 - L*(2*n+1)) ≤
      Fintype.card {x : Fin s → Input L → E //
        ∀ o, contract (extend E (tensor s n b)) x o = 0} := by
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (hL ▸ hm : finrank F K ∣ finrank F E)
  let V := {x : Fin s → Input L → E // fixedZero (initial n) x}
  choose x hx he using fun u : V => realize hL b φ u
  rw [← initial_cost hp hs, ← count_fixed]
  apply Fintype.card_le_of_injective (fun u : V => ⟨x u,hx u⟩)
  intro u w huv
  have hh : x u = x w := congrArg Subtype.val huv
  apply Subtype.ext
  funext i ⟨v,t⟩
  rw [← he u, ← he w, hh]

end
end TruthMines.Results.CyclicCover
