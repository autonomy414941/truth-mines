/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Statement.Rectangular
public import TruthMines.Results.SharpInseparableSlice.Common
import Mathlib.Tactic

/-! Zero padding into the disjoint union of the coordinate sets is
exactly rank preserving, also for simultaneous covers. This verifies
the scope of the arbitrary-format statement. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Rectangular

open Finset Module
open scoped Classical

noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ} [NeZero d]
  {I : Fin d→ Type} [∀ i,Fintype (I i)]

def padIndex (a : ∀ i,I i) : Fin d→Σ i,I i :=
  fun i => ⟨i,a i⟩

private theorem padIndex_injective : Function.Injective (padIndex (I:=I)) := by
  intro a b h
  funext i
  have he := congrFun h i
  exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp he).2

def unpadIndex (a : Fin d→Σ i,I i) (h : ∀ i,(a i).1=i) : ∀ i,I i :=
  fun i => cast (congrArg I (h i)) (a i).2

private theorem pad_unpad (a : Fin d→Σ i,I i) (h : ∀ i,(a i).1=i) :
    padIndex (unpadIndex a h)=a := by
  funext i
  unfold padIndex unpadIndex
  exact Sigma.ext (h i).symm (cast_heq _ _)

def pad (T : (∀ i,I i)→ K) : (Fin d→Σ i,I i)→ K :=
  fun a => if h : ∀ i,(a i).1=i then T (unpadIndex a h) else 0

@[simp] theorem pad_apply (T : (∀ i,I i)→ K) (a : ∀ i,I i) :
    pad T (padIndex a)=T a := by
  rw [pad,dif_pos (show ∀ i,(padIndex a i).1=i from fun _ => rfl)]
  rfl

def padLinear : ((∀ i,I i)→ K)→ₗ[K]((Fin d→Σ i,I i)→ K) where
  toFun := pad
  map_add' T U := by
    funext a
    by_cases h : ∀ i,(a i).1=i
    · simp only [pad,dif_pos h,Pi.add_apply]
    · simp only [Pi.add_apply,pad,dif_neg h,add_zero]
  map_smul' c T := by
    funext a
    by_cases h : ∀ i,(a i).1=i
    · simp only [pad,dif_pos h,Pi.smul_apply,RingHom.id_apply]
    · simp only [Pi.smul_apply,pad,dif_neg h,smul_zero]

def padSpace (W : Submodule K ((∀ i,I i)→ K)) :
    Submodule K ((Fin d→Σ i,I i)→ K) := W.map padLinear

def restrict (i : Fin d) : ((Σ j,I j)→ K)→ₗ[K](I i→ K) where
  toFun x a := x ⟨i,a⟩
  map_add' x y := rfl
  map_smul' c x := rfl

theorem restrict_surjective (i : Fin d) : Function.Surjective (restrict (K:=K) (I:=I) i) := by
  intro y
  refine ⟨fun a => if h : a.1=i then y (cast (congrArg I h) a.2) else 0,?_⟩
  funext a
  simp [restrict]

theorem padded_form (T : (∀ i,I i)→ K) (x : Fin d→(Σ i,I i)→ K) :
    Core.Algebra.SliceRank.form (pad T) x=form T (fun i => restrict i (x i)) := by
  unfold Core.Algebra.SliceRank.form form
  symm
  apply Fintype.sum_of_injective padIndex padIndex_injective
  · intro a ha
    have hn : ¬∀ i,(a i).1=i := fun h => ha ⟨unpadIndex a h,pad_unpad a h⟩
    simp [pad,hn]
  · intro a
    simp [padIndex,restrict]

private theorem codim_comap {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (f : A→ₗ[K]B) (hf : Function.Surjective f) (V : Submodule K B) :
    finrank K A-finrank K (V.comap f)=finrank K B-finrank K V := by
  let g := V.mkQ.comp f
  have hg : Function.Surjective g := V.mkQ_surjective.comp hf
  have hker : LinearMap.ker g=V.comap f := by
    ext x
    simp [g,LinearMap.mem_ker,Submodule.Quotient.mk_eq_zero]
  have hr := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,hker] at hr
  have hV := V.finrank_quotient_add_finrank
  omega

private theorem codim_map {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (f : A→ₗ[K]B) (hf : Function.Surjective f) (U : Submodule K A) :
    finrank K B-finrank K (U.map f)≤ finrank K A-finrank K U := by
  rw [← codim_comap f hf]
  have h : U≤(U.map f).comap f := fun x hx => ⟨x,hx,rfl⟩
  exact Nat.sub_le_sub_left (Submodule.finrank_mono h) _

/-- Exact preservation of the common-box minimum under zero padding. -/
theorem padding_rank (W : Submodule K ((∀ i,I i)→ K)) :
    rank W=commonRank (padSpace W) := by
  classical
  apply le_antisymm
  · obtain ⟨U,hU,hcost⟩ := Common.optimal (padSpace W)
    let V (i : Fin d) := (U i).map (restrict i)
    apply Nat.find_min' (cover_exists W)
    refine ⟨V,?_,?_⟩
    · intro T hT x hx
      choose y hy hyx using hx
      have hTf : pad T∈padSpace W := ⟨T,hT,rfl⟩
      have he := hU (pad T) hTf y hy
      rw [padded_form] at he
      simpa [funext hyx] using he
    · refine (sum_le_sum (s:=univ) (fun i _ => ?_)).trans hcost
      have he := codim_map (restrict (K:=K) (I:=I) i) (restrict_surjective i) (U i)
      simpa [finrank_pi,V] using he
  · obtain ⟨V,hV,hcost⟩ := Nat.find_spec (cover_exists W)
    let U (i : Fin d) := (V i).comap (restrict i)
    apply Common.rank_le
    refine ⟨U,?_,?_⟩
    · rintro T ⟨T₀,hT₀,rfl⟩ x hx
      change Core.Algebra.SliceRank.form (pad T₀) x=0
      rw [padded_form]
      exact hV T₀ hT₀ _ hx
    · have he (i : Fin d) : Fintype.card (Σ j,I j)-finrank K (U i)=
        Fintype.card (I i)-finrank K (V i) := by
        simpa [finrank_pi,U] using codim_comap (restrict (K:=K) (I:=I) i)
          (restrict_surjective i) (V i)
      simpa only [Core.Algebra.SliceRank.cost,cost,he,rank] using hcost

theorem change_pad (T : (∀ i,I i)→ K) :
    Core.Algebra.SliceRank.change L (pad T)=pad (change L T) := by
  funext a
  by_cases h : ∀ i,(a i).1=i
  · simp only [Core.Algebra.SliceRank.change,change,pad,dif_pos h]
  · simp only [Core.Algebra.SliceRank.change,change,pad,dif_neg h,map_zero]

theorem change_padSpace (W : Submodule K ((∀ i,I i)→ K)) :
    (changeSpace L W).map padLinear =
      TruthMines.Results.SharpInseparableSlice.changeSpace L (padSpace W) := by
  unfold changeSpace TruthMines.Results.SharpInseparableSlice.changeSpace padSpace
  rw [Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
    exact ⟨pad T,⟨T,hT,rfl⟩,change_pad T⟩
  · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
    exact ⟨change L T,⟨T,hT,rfl⟩,(change_pad T).symm⟩

end
end TruthMines.Results.SharpInseparableSlice.Rectangular
