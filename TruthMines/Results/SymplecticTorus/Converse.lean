module

public import TruthMines.Results.SymplecticTorus.Origin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

open scoped Classical
variable {P : Type} {D : Blocks G P} {i j k : P}

namespace KummerCoordinates

/-- A tuple of sum zero is determined by its differences. -/
lemma ext_differences (Q : KummerCoordinates A D)
    (he : ∀ i j, j ∈ D.block i → Q.q i x - Q.q j x = Q.q i y - Q.q j y) :
    x = y := by
  apply Q.ext
  intro i
  have e : ((D.block i).card : ℝ) • (Q.q i x - Q.q i y) = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← Finset.sum_const]
    calc
      _ = ∑ j ∈ D.block i, (Q.q j x - Q.q j y) := by
        apply Finset.sum_congr rfl
        intro j hj
        calc
          _ = (Q.q i x - Q.q j x) - (Q.q i y - Q.q j y) + (Q.q j x - Q.q j y) := by abel
          _ = _ := by rw [he i j hj]; abel
      _ = 0 := by rw [Finset.sum_sub_distrib,Q.total,Q.total,sub_zero]
  have hn : ((D.block i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i,D.self i⟩).ne'
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hn)

lemma fixes (Q : KummerCoordinates A D) (f : P → V)
    (hx : ∀ i j, j ∈ D.block i → Q.q i x - Q.q j x = f i - f j)
    (he : ∀ i, f (D.σ h i) = f i) : A.ρ h x = x := by
  apply Q.ext_differences
  intro i j hij
  obtain ⟨u,rfl⟩ := (D.σ h).surjective i
  obtain ⟨v,rfl⟩ := (D.σ h).surjective j
  have hv : v ∈ D.block u := by
    simpa using D.permutes h⁻¹ _ _ hij
  rw [Q.equivariant,Q.equivariant,hx _ _ hv,hx _ _ hij,he,he]

lemma dimension (Q : KummerCoordinates A D) (hij : j ∈ D.block i) (hne : i ≠ j)
    (hg : D.σ g = Equiv.swap i j) : finrank ℝ (A.normal g) = 4 := by
  let l : A.normal g →ₗ[ℝ] Q.L :=
    { toFun := fun u => ⟨Q.q i u.val, Q.target _ _⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
  have he (x : V) : Q.q i (A.move g x) = Q.q i x - Q.q j x := by
    rw [Q.swap hg]
    simp [pairRow,Ne.symm hne]
  have hi : Function.Injective l := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    have e : Q.q i (A.move g x) = Q.q i (A.move g y) := congrArg Subtype.val h
    rw [he,he] at e
    apply Subtype.ext
    exact Q.ext fun k => by rw [Q.swap hg,Q.swap hg,e]
  have hs : Function.Surjective l := by
    intro u
    let f := fun a : P => if i = a then u.val else 0
    have hf : ∀ a, f a ∈ Q.L := fun a => by
      unfold f
      split
      · exact u.property
      · exact Q.L.zero_mem
    obtain ⟨x,hx⟩ := Q.differences f hf
    refine ⟨⟨A.move g x,A.move_mem _ _⟩,Subtype.ext ?_⟩
    change Q.q i (A.move g x) = u.val
    rw [he,hx _ _ hij]
    simp [f,hne]
  exact (LinearEquiv.ofBijective l ⟨hi,hs⟩).finrank_eq.trans Q.rank

/-- The centered characteristic function of the moved pair is fixed by
its centralizer. A third vertex ensures that it is nonzero. -/
lemma tangent [FiniteDimensional ℝ V] (Q : KummerCoordinates A D) (hg : D.σ g = Equiv.swap i j)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : k ∈ D.block i) :
    ∃ x : V, x ≠ 0 ∧ ∀ h, Commute h g → A.ρ h x = x := by
  have hn : Nontrivial Q.L := finrank_pos_iff.mp (by rw [Q.rank]; decide)
  obtain ⟨u,hu⟩ := exists_ne (0 : Q.L)
  let f := fun a => if D.σ g a = a then (0:V) else u.val
  have hf : ∀ a, f a ∈ Q.L := fun a => by
    unfold f
    split
    · exact Q.L.zero_mem
    · exact u.property
  obtain ⟨x,hx⟩ := Q.differences f hf
  refine ⟨x,?_,fun h hc => Q.fixes f hx ?_⟩
  · intro e
    have t := hx i k hk
    rw [e,map_zero,map_zero,sub_zero] at t
    simp only [f,hg,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk),
      ite_eq_right (Ne.symm hij),ite_true,sub_zero] at t
    exact hu (Subtype.ext t.symm)
  · intro a
    have e : D.σ g (D.σ h a) = D.σ h (D.σ g a) := by
      rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← map_mul,← map_mul,hc.eq]
    simp only [f,e,EmbeddingLike.apply_eq_iff_eq]

end KummerCoordinates

theorem mirror_of_kummer [FiniteDimensional ℝ V] (hk : A.kummer) : A.hasThird ∧ ∃ g x, A.sector g x := by
  obtain ⟨P,_,hne,D,Q,c,hs,_⟩ := hk
  obtain ⟨b⟩ := hne
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp (D.size b)
  rw [← D.same _ _ hi] at hj hk
  obtain ⟨g,hg,ho⟩ := hs i j hj
  have hx : A.sector g c := ⟨Q.dimension hj ij hg,ho⟩
  obtain ⟨v,hv,hf⟩ := Q.tangent hg ij ik jk hk
  exact ⟨Or.inr ⟨g,c,v,hx,hv,hf g (Commute.refl g),fun a ha _ => hf a ha⟩,g,c,hx⟩

end TruthMines.Results.SymplecticTorus.Action
