/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnParseval
import Mathlib.Tactic.Group

/-! # Actual retained-radical rational Whittaker stage subgroups. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped Classical
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- Actual ambient group of a tail radical and a prescribed subgroup
in the leading block, with unique semidirect coordinates proved below. -/
def tailLeviSubgroup (h : m≤n) (L : Subgroup (Gn m R)) : Subgroup (Gn n R) where
  carrier := {g | ∃ u : (afterColumns n m).grp R,∃ a : L,g=u.val*leadingBlockGL h a.val}
  one_mem' := ⟨1,1,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u,a,rfl⟩ ⟨v,b,rfl⟩
    let v' : (afterColumns n m).grp R :=
      ⟨leadingBlockGL h a.val*v.val*(leadingBlockGL h a.val)⁻¹,
        leadingBlock_conj_radical_mem h a.val v⟩
    refine ⟨u*v',a*b,?_⟩
    change _ = u.val*v'.val*leadingBlockGL h (a.val*b.val)
    rw [map_mul]
    dsimp only [v']
    group
  inv_mem' := by
    rintro _ ⟨u,a,rfl⟩
    let u' : (afterColumns n m).grp R :=
      ⟨leadingBlockGL h a.val⁻¹*(u⁻¹).val*(leadingBlockGL h a.val⁻¹)⁻¹,
        leadingBlock_conj_radical_mem h a.val⁻¹ u⁻¹⟩
    refine ⟨u',a⁻¹,?_⟩
    change _ = u'.val*leadingBlockGL h a.val⁻¹
    dsimp only [u']
    simp only [map_inv,Subgroup.coe_inv]
    group

theorem afterColumns_le_tailLeviSubgroup (h : m≤n) (L : Subgroup (Gn m R)) :
    (afterColumns n m).grp R ≤ tailLeviSubgroup h L := by
  intro u hu
  exact ⟨⟨u,hu⟩,1,by simp⟩

theorem leadingBlock_mem_tailLeviSubgroup (h : m≤n) (L : Subgroup (Gn m R)) (a : L) :
    leadingBlockGL h a.val ∈ tailLeviSubgroup h L := by
  exact ⟨1,a,by simp⟩

theorem tailLeviSubgroup_mono (h : m≤n) {L M : Subgroup (Gn m R)} (hLM : L≤M) :
    tailLeviSubgroup h L ≤ tailLeviSubgroup h M := by
  rintro _ ⟨u,a,rfl⟩
  exact ⟨u,⟨a.val,hLM a.property⟩,rfl⟩

theorem tailLevi_product_matrix (h : m≤n) (u : (afterColumns n m).grp R) (a : Gn m R) :
    (u.val*leadingBlockGL h a).val =
      upperBlocks h a.val (radicalCrossBlock h u) (radicalTailBlock h u) := by
  change u.val.val*(leadingBlockGL h a).val=_
  rw [radical_matrix_eq_upperBlocks]
  let E := Matrix.reindexRingEquiv R (leadingBlockEquiv h)
  let X := radicalCrossBlock h u
  let D := radicalTailBlock h u
  let I := (1 : Matrix (Fin (n-m)) (Fin (n-m)) R)
  change E (Matrix.fromBlocks 1 X 0 D)*E (Matrix.fromBlocks a.val 0 0 I)=
    E (Matrix.fromBlocks a.val X 0 D)
  rw [← map_mul]
  congr 1
  simp [I,Matrix.fromBlocks_multiply]

theorem tailLevi_product_head (h : m≤n) (u : (afterColumns n m).grp R)
    (a : Gn m R) (i j : Fin m) :
    (u.val*leadingBlockGL h a) (Fin.castLE h i) (Fin.castLE h j)=a i j := by
  rw [tailLevi_product_matrix,upperBlocks_apply_head_head]

/-- Genuine ordered product coordinates, uniquely recovering the leading
block from the actual ambient matrix. -/
def tailLeviCoordinates (h : m≤n) (L : Subgroup (Gn m R)) :
    ((afterColumns n m).grp R × L) ≃ tailLeviSubgroup h L :=
  Equiv.ofBijective (fun x=>⟨x.1.val*leadingBlockGL h x.2.val,⟨x.1,x.2,rfl⟩⟩) ⟨by
    rintro ⟨u,a⟩ ⟨v,b⟩ he
    have he' : u.val*leadingBlockGL h a.val=v.val*leadingBlockGL h b.val := congrArg Subtype.val he
    have hab : a=b := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      rw [←tailLevi_product_head h u a.val,←tailLevi_product_head h v b.val,he']
    subst b
    exact Prod.ext (Subtype.ext (mul_right_cancel he')) rfl,
    fun g=>by
      obtain ⟨u,a,hg⟩ := g.property
      exact ⟨(u,a),Subtype.ext hg.symm⟩⟩

@[simp] theorem tailLeviCoordinates_apply (h : m≤n) (L : Subgroup (Gn m R))
    (u : (afterColumns n m).grp R) (a : L) :
    (tailLeviCoordinates h L (u,a)).val=u.val*leadingBlockGL h a.val := rfl

theorem tailLeviCoordinates_mul (h : m≤n) (L : Subgroup (Gn m R))
    (u v : (afterColumns n m).grp R) (a b : L) :
    tailLeviCoordinates h L (u,a)*tailLeviCoordinates h L (v,b)=
      tailLeviCoordinates h L
        (u*⟨leadingBlockGL h a.val*v.val*(leadingBlockGL h a.val)⁻¹,
          leadingBlock_conj_radical_mem h a.val v⟩,a*b) := by
  apply Subtype.ext
  change (u.val*leadingBlockGL h a.val)*(v.val*leadingBlockGL h b.val)=
    (u.val*(leadingBlockGL h a.val*v.val*(leadingBlockGL h a.val)⁻¹))*
      leadingBlockGL h (a.val*b.val)
  rw [map_mul]
  group

/-- The native leading-block projection is multiplicative on the actual
tail--Levi subgroup. -/
def tailLeviProjection (h : m≤n) (L : Subgroup (Gn m R)) :
    tailLeviSubgroup h L→*L where
  toFun g := ((tailLeviCoordinates h L).symm g).2
  map_one' := by
    have he : tailLeviCoordinates h L (1,1)=1 := by
      apply Subtype.ext
      simp
    rw [←he,Equiv.symm_apply_apply]
  map_mul' g k := by
    obtain ⟨⟨u,a⟩,rfl⟩ := (tailLeviCoordinates h L).surjective g
    obtain ⟨⟨v,b⟩,rfl⟩ := (tailLeviCoordinates h L).surjective k
    rw [tailLeviCoordinates_mul,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem tailLeviProjection_apply (h : m≤n) (L : Subgroup (Gn m R))
    (u : (afterColumns n m).grp R) (a : L) :
    tailLeviProjection h L (tailLeviCoordinates h L (u,a))=a := by
  change ((tailLeviCoordinates h L).symm (tailLeviCoordinates h L (u,a))).2=_
  rw [Equiv.symm_apply_apply]

/-- The leading embedding on actual matrix entries. -/
theorem leadingBlockGL_self (g : Gn n R) : leadingBlockGL (le_refl n) g=g := by
  apply GeneralLinearGroup.ext
  intro i j
  simp [leadingBlockGL_entry,i.isLt,j.isLt]

section Field
variable {F : Type*} [Field F] {r : ℕ}

theorem mirabolicColumn_val_eq_columnVector (x : Fin r→F) :
    (Whittaker.mirabolicColumn r F (Multiplicative.ofAdd x)).val=
      (columnVector (Nat.lt_succ_self r) x).val := by
  apply GeneralLinearGroup.ext
  intro i j
  refine Fin.lastCases ?_ (fun i=>?_) i <;>
    refine Fin.lastCases ?_ (fun j=>?_) j
  · rw [show (Whittaker.mirabolicColumn r F (Multiplicative.ofAdd x)).val
      (Fin.last r) (Fin.last r)=1 by
        exact Whittaker.mirabolicBlock_entry₂₂ _ _]
    rw [(columnVector (Nat.lt_succ_self r) x).property (by simp)]
    simp
  · change (Whittaker.mirabolicBlock 1 _).val (Fin.last r) j.castSucc=_
    rw [Whittaker.mirabolicBlock_entry₂₁,
      (columnVector (Nat.lt_succ_self r) x).property (by simp [Fin.lt_def])]
    change (0:F)=(1 : Matrix (Fin (r+1)) (Fin (r+1)) F) (Fin.last r) j.castSucc
    have hn : Fin.last r≠j.castSucc := by
      intro he
      have he' : r=j.val := congrArg (fun k : Fin (r+1)=>k.val) he
      omega
    simp [hn]
  · change (Whittaker.mirabolicBlock 1 _).val i.castSucc (Fin.last r)=_
    rw [Whittaker.mirabolicBlock_entry₁₂]
    exact (columnVector_entry (Nat.lt_succ_self r) x i).symm
  · change (Whittaker.mirabolicBlock 1 _).val i.castSucc j.castSucc=_
    rw [Whittaker.mirabolicBlock_entry₁₁,
      (columnVector (Nat.lt_succ_self r) x).property (by
          simp [Nat.ne_of_lt j.isLt])]
    simp [Matrix.one_apply]

private theorem columnVector_surjective (h : r<n) :
    Function.Surjective (columnVector (R:=F) h) := by
  intro c
  let x : Fin r→F := fun i=>c.val (Fin.castLE (Nat.le_of_lt h) i) ⟨r,h⟩
  refine ⟨x,Subtype.ext (Units.ext ?_)⟩
  apply (columnVector h x).property.ext_mat c.property
  intro i j hij
  let k:=columnIndexEquiv h ⟨(i,j),hij⟩
  have hi : Fin.castLE (Nat.le_of_lt h) k=i := Fin.ext rfl
  have hj : (⟨r,h⟩:Fin n)=j := Fin.ext ((singleColumn_lt r i j).mp hij).2.symm
  rw [←hi,←hj,columnVector_entry]

private theorem afterColumns_step_factor (h : r<n)
    (u : (afterColumns n r).grp F) :
    ∃ a : (afterColumns n (r+1)).grp F, ∃ x : Fin r→F,
      u.val=a.val*(columnVector h x).val := by
  let s:=afterColumns_singleColumn_split n r
  let b:=s.project F u
  let k:=u*(s.lift F b)⁻¹
  have hk : k ∈ (s.project F).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,s.project_lift]
    exact mul_inv_cancel b
  let a : (afterColumns n (r+1)).grp F := ⟨k.val,(s.mem_project_ker k).mp hk⟩
  obtain ⟨x,hx⟩:=columnVector_surjective h b
  refine ⟨a,x,?_⟩
  rw [hx]
  change u.val=u.val*b.val⁻¹*b.val
  group

/-- Descending one column identifies the larger genuine rational subgroup
with the full preceding leading GL times the smaller radical. -/
theorem tailLevi_mirabolic_step (h : r<n) :
    tailLeviSubgroup (Nat.succ_le_of_lt h) (mirabolicSubgroup (r+1) F)=
      tailLeviSubgroup (Nat.le_of_lt h) (⊤ : Subgroup (Gn r F)) := by
  ext g
  constructor
  · rintro ⟨u,a,rfl⟩
    obtain ⟨x,hx⟩:=mirabolic_eq_column_mul_levi a
    let s:=afterColumns_singleColumn_split n r
    let u' : (afterColumns n r).grp F :=
      patternInclusion _ _ s.left_le u*patternInclusion _ _ s.right_le (columnVector h x)
    refine ⟨u',⟨mirabolicTopLeft a,Subgroup.mem_top _⟩,?_⟩
    have hv : a.val=(mirabolicColumn r F (Multiplicative.ofAdd x)).val*
        (mirabolicLevi r F (mirabolicTopLeft a)).val := by
      exact congrArg Subtype.val hx
    rw [hv,map_mul,mirabolicColumn_val_eq_columnVector,mirabolicLevi_val_eq_leadingBlock,
      leadingBlockGL_columnVector h x,leadingBlockGL_trans]
    change u.val*((columnVector h x).val*leadingBlockGL (Nat.le_of_lt h) (mirabolicTopLeft a)) =
      (u.val*(columnVector h x).val)*leadingBlockGL (Nat.le_of_lt h) (mirabolicTopLeft a)
    rw [mul_assoc]
  · rintro ⟨u,a,rfl⟩
    obtain ⟨v,x,hx⟩:=afterColumns_step_factor h u
    refine ⟨v,mirabolicColumn r F (Multiplicative.ofAdd x)*mirabolicLevi r F a.val,?_⟩
    simp only [Subgroup.coe_mul,map_mul,mirabolicColumn_val_eq_columnVector,
      mirabolicLevi_val_eq_leadingBlock,leadingBlockGL_trans]
    rw [leadingBlockGL_columnVector h x,hx,mul_assoc]

/-- The subgroup chain at rank r is defined using actual mirabolic
matrices, not an abstract isomorphic substitute. -/
def rationalWhittakerStage (n r : ℕ) (h : r≤n) (F : Type*) [Field F] :
    Subgroup (Gn n F) := tailLeviSubgroup h (mirabolicSubgroup r F)

theorem rationalWhittakerStage_step (h : r<n) :
    rationalWhittakerStage n r (Nat.le_of_lt h) F ≤
      rationalWhittakerStage n (r+1) (Nat.succ_le_of_lt h) F := by
  rw [rationalWhittakerStage,rationalWhittakerStage,tailLevi_mirabolic_step h]
  exact tailLeviSubgroup_mono _ le_top


/-- The actual leading projection of the unipotent-radical extension. -/
def fullTailLeviHead (h : r≤n) :
    tailLeviSubgroup h (⊤ : Subgroup (Gn r F))→*Gn r F :=
  (⊤ : Subgroup (Gn r F)).subtype.comp (tailLeviProjection h ⊤)

theorem fullTailLeviHead_surjective (h : r≤n) :
    Function.Surjective (fullTailLeviHead (F:=F) h) := by
  intro a
  refine ⟨tailLeviCoordinates h ⊤ (1,⟨a,Subgroup.mem_top _⟩),?_⟩
  change (tailLeviProjection h ⊤ (tailLeviCoordinates h ⊤
    (1,⟨a,Subgroup.mem_top _⟩))).val=a
  rw [tailLeviProjection_apply]

theorem tailLevi_subgroup_comap_head (h : r≤n) (L : Subgroup (Gn r F)) :
    (tailLeviSubgroup h L).comap (tailLeviSubgroup h ⊤).subtype =
      L.comap (fullTailLeviHead h) := by
  ext g
  obtain ⟨⟨u,a⟩,rfl⟩ := (tailLeviCoordinates h ⊤).surjective g
  change (u.val*leadingBlockGL h a.val)∈tailLeviSubgroup h L ↔
    (tailLeviProjection h ⊤ (tailLeviCoordinates h ⊤ (u,a))).val ∈ L
  rw [tailLeviProjection_apply]
  constructor
  · rintro ⟨v,b,hb⟩
    have he : a.val=b.val := by
      apply GeneralLinearGroup.ext
      intro i j
      rw [←tailLevi_product_head h u a.val,←tailLevi_product_head h v b.val,hb]
    exact he.symm ▸ b.property
  · intro ha
    exact ⟨u,⟨a.val,ha⟩,rfl⟩

/-- Relative rational cosets of two adjacent Whittaker stages are the
actual preceding-rank mirabolic cosets, via the true leading projection. -/
def tailLeviRelativeCosetEquiv (h : r≤n) (L : Subgroup (Gn r F)) :
    (tailLeviSubgroup h (⊤ : Subgroup (Gn r F))) ⧸
        L.comap (fullTailLeviHead h) ≃
      (Gn r F ⧸ L) := by
  let p:=fullTailLeviHead (F:=F) h
  let f : _ → Gn r F ⧸ L :=
    Quotient.map p fun x y hxy=>by
      apply QuotientGroup.leftRel_apply.mpr
      rw [←map_inv,←map_mul]
      have hh : x⁻¹*y∈L.comap p := QuotientGroup.leftRel_apply.mp hxy
      exact hh
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y hxy=>?_
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    change p (x⁻¹*y)∈L
    rw [map_mul,map_inv]
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact hxy)
  · intro a
    obtain ⟨x,hx⟩ := (fullTailLeviHead_surjective h) a.out
    refine ⟨QuotientGroup.mk x,?_⟩
    change QuotientGroup.mk (p x)=a
    rw [hx]
    exact Quotient.out_eq a



theorem tailLeviRelativeCosetEquiv_apply (h : r≤n) (L : Subgroup (Gn r F))
    (a : tailLeviSubgroup h (⊤ : Subgroup (Gn r F))) :
    tailLeviRelativeCosetEquiv h L (inverseCoset (L.comap (fullTailLeviHead h)) a)=
      inverseCoset L (fullTailLeviHead h a) := by
  change QuotientGroup.mk (fullTailLeviHead h a⁻¹)=QuotientGroup.mk (fullTailLeviHead h a)⁻¹
  rw [map_inv]


theorem rationalWhittakerStage_end :
    rationalWhittakerStage n n (le_refl n) F=mirabolicSubgroup n F := by
  ext g
  constructor
  · rintro ⟨u,a,rfl⟩
    have hu : u.val=1 := by
      apply GeneralLinearGroup.ext
      intro i j
      exact u.property (afterColumns_empty i j)
    rw [hu,one_mul,leadingBlockGL_self]
    exact a.property
  · intro hg
    refine ⟨1,⟨g,hg⟩,?_⟩
    simp [leadingBlockGL_self]

theorem mirabolicSubgroup_one_eq_bot :
    mirabolicSubgroup 1 F=⊥ := by
  ext g
  constructor
  · intro hg
    rw [Subgroup.mem_bot]
    apply GeneralLinearGroup.ext
    intro i j
    exact hg (fun k=>by have : k=i:=Subsingleton.elim k i; rw [this]) j
  · intro hg
    rw [Subgroup.mem_bot] at hg
    rw [hg]
    exact Subgroup.one_mem _

theorem rationalWhittakerStage_one (h : 1≤n) :
    rationalWhittakerStage n 1 h F=(Pattern.full n).grp F := by
  ext g
  rw [rationalWhittakerStage,←afterColumns_one]
  constructor
  · rintro ⟨u,a,rfl⟩
    have ha : a.val=1 := by
      have hm : a.val∈(⊥ : Subgroup (Gn 1 F)) := by
        simpa only [←mirabolicSubgroup_one_eq_bot] using a.property
      exact Subgroup.mem_bot.mp hm
    simp [ha]
  · intro hg
    exact ⟨⟨g,hg⟩,1,by simp⟩


end Field

end TruthMines.Core.NumberTheory.Automorphic.Global
end
