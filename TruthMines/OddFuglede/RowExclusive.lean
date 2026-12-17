module

public import TruthMines.OddFuglede.ColumnExclusive

/-!
# Characteristic-two odd-multiplicity row supports and the equal low-class lock
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function Polynomial

section RowOddSupport

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

def rowFiberCount (p R : ℕ) (A : I → ℤ) (u : ZMod p) (z : ZMod R) : ℕ :=
  Fintype.card {i : Class p A u // (A i.val : ZMod R) = z}

def rowOdd (p R : ℕ) [NeZero R] (A : I → ℤ) (u : ZMod p) : Finset (ZMod R) :=
  univ.filter fun z => Odd (rowFiberCount p R A u z)

def rowMult (p R : ℕ) [NeZero p] [NeZero R] (A : I → ℤ) (z : ZMod R) : ℕ :=
  ((univ : Finset (ZMod p)).filter fun u => z ∈ rowOdd p R A u).card

def sharedRows (p R : ℕ) [NeZero p] [NeZero R] (A : I → ℤ) : Finset (ZMod R) :=
  univ.filter fun z => 2 ≤ rowMult p R A z

def exclRows (p R : ℕ) [NeZero p] [NeZero R] (A : I → ℤ) (u : ZMod p) : Finset (ZMod R) :=
  (rowOdd p R A u).filter fun z => rowMult p R A z = 1

lemma rowMult_pos_of_mem [NeZero p] [NeZero R] {u : ZMod p} {z : ZMod R}
    (hz : z ∈ rowOdd p R A u) : 1 ≤ rowMult p R A z :=
  Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hz⟩⟩

lemma mem_shared_of_not_excl [NeZero p] [NeZero R] {u : ZMod p} {z : ZMod R}
    (hz : z ∈ rowOdd p R A u) (hne : z ∉ exclRows p R A u) :
    z ∈ sharedRows p R A := by
  have hpos := rowMult_pos_of_mem hz
  simp only [exclRows, sharedRows, mem_filter, mem_univ, true_and] at hne ⊢
  have h1 : rowMult p R A z ≠ 1 := fun h => hne ⟨hz, h⟩
  omega

lemma exclRows_and_shared_le_R [NeZero p] [NeZero R] :
    (∑ u : ZMod p, (exclRows p R A u).card) + (sharedRows p R A).card ≤ R := by
  have hdisj_excl : ((univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint
      (exclRows p R A) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (exclRows p R A u₁) (exclRows p R A u₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [exclRows, mem_filter] at hz₁ hz₂
    have h2 : 2 ≤ rowMult p R A z := by
      dsimp [rowMult]
      have hsub : ({u₁, u₂} : Finset (ZMod p)) ⊆
          (univ : Finset (ZMod p)).filter (fun u => z ∈ rowOdd p R A u) := by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hz₁.1⟩
        · exact mem_filter.mpr ⟨mem_univ _, hz₂.1⟩
      calc
        2 = ({u₁, u₂} : Finset (ZMod p)).card := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    omega
  have hdisj_sh : Disjoint (univ.biUnion (exclRows p R A)) (sharedRows p R A) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_biUnion] at hz₁
    obtain ⟨u, _, hzu⟩ := hz₁
    simp only [exclRows, sharedRows, mem_filter, mem_univ, true_and] at hzu hz₂
    omega
  calc
    (∑ u : ZMod p, (exclRows p R A u).card) + (sharedRows p R A).card
      = (univ.biUnion (exclRows p R A)).card + (sharedRows p R A).card := by
          rw [card_biUnion hdisj_excl]
    _ = (univ.biUnion (exclRows p R A) ∪ sharedRows p R A).card :=
          (card_union_of_disjoint hdisj_sh).symm
    _ ≤ (univ : Finset (ZMod R)).card := card_le_card (subset_univ _)
    _ = R := ZMod.card R

lemma rowOdd_card_split [NeZero p] [NeZero R] (u : ZMod p) :
    (rowOdd p R A u).card =
      (exclRows p R A u).card + (rowOdd p R A u ∩ sharedRows p R A).card := by
  have hpart : rowOdd p R A u =
      exclRows p R A u ∪ (rowOdd p R A u ∩ sharedRows p R A) := by
    ext z
    simp only [exclRows, sharedRows, mem_union, mem_filter, mem_inter, mem_univ, true_and]
    constructor
    · intro hz
      have hpos := rowMult_pos_of_mem hz
      by_cases h1 : rowMult p R A z = 1
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, by omega⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩)
      · exact hz
      · exact hz
  have hdisj : Disjoint (exclRows p R A u) (rowOdd p R A u ∩ sharedRows p R A) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [exclRows, sharedRows, mem_filter, mem_inter, mem_univ, true_and] at hz₁ hz₂
    omega
  conv_lhs => rw [hpart]
  exact card_union_of_disjoint hdisj

lemma sum_rowOdd_card_eq [NeZero p] [NeZero R] :
    ∑ u : ZMod p, (rowOdd p R A u).card =
      (∑ u : ZMod p, (exclRows p R A u).card) +
        ∑ z ∈ sharedRows p R A, rowMult p R A z := by
  have h1 : ∀ u : ZMod p, (rowOdd p R A u ∩ sharedRows p R A).card =
      ∑ z ∈ sharedRows p R A, if z ∈ rowOdd p R A u then 1 else 0 := by
    intro u
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  calc
    ∑ u : ZMod p, (rowOdd p R A u).card
      = ∑ u : ZMod p, ((exclRows p R A u).card +
          (rowOdd p R A u ∩ sharedRows p R A).card) :=
          Finset.sum_congr rfl fun u _ => rowOdd_card_split u
    _ = (∑ u : ZMod p, (exclRows p R A u).card) +
          ∑ u : ZMod p, ∑ z ∈ sharedRows p R A,
            (if z ∈ rowOdd p R A u then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun u _ => h1 u
    _ = (∑ u : ZMod p, (exclRows p R A u).card) +
          ∑ z ∈ sharedRows p R A, rowMult p R A z := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [rowMult]
          rw [Finset.card_filter]

lemma exists_other_low_of_mem_shared [NeZero p] [NeZero R] {z : ZMod R}
    (hz : z ∈ sharedRows p R A) (u : ZMod p) :
    ∃ v : ZMod p, v ≠ u ∧ z ∈ rowOdd p R A v := by
  rw [sharedRows, mem_filter] at hz
  have hcard : 1 < ((univ : Finset (ZMod p)).filter fun v => z ∈ rowOdd p R A v).card := by
    dsimp [rowMult] at hz; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [mem_filter] at hu₁ hu₂
  by_cases he : u₁ = u
  · subst he; exact ⟨u₂, hne.symm, hu₂.2⟩
  · exact ⟨u₁, he, hu₁.2⟩

lemma exists_elem_of_mem_rowOdd [NeZero R] {u : ZMod p} {z : ZMod R}
    (hz : z ∈ rowOdd p R A u) :
    ∃ i : Class p A u, (A i.val : ZMod R) = z := by
  rw [rowOdd, mem_filter] at hz
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Odd.pos hz.2)
  exact ⟨i.val, i.property⟩

end RowOddSupport

section RowFactorizationK2

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

def Umat (R : ℕ) (ζ2 : K2) (A : I → ℤ) (u : ZMod p) : Matrix (Class p A u) (ZMod R) K2 :=
  Matrix.of fun i y => ζ2 ^ (A i.val * (y.cast : ℤ))

def UDual (R : ℕ) (ζ2 : K2) (A : I → ℤ) (u : ZMod p) : Matrix (ZMod R) (Class p A u) K2 :=
  Matrix.of fun y i => ζ2 ^ (-(A i.val * (y.cast : ℤ)))

def Vmat (R : ℕ) [NeZero R] (ζ2 : K2) (A : I → ℤ) (u : ZMod p) :
    Matrix (rowOdd p R A u) (ZMod R) K2 :=
  Matrix.of fun z y => ζ2 ^ ((z.val.cast : ℤ) * (y.cast : ℤ))

def VDual (R : ℕ) [NeZero R] (ζ2 : K2) (A : I → ℤ) (u : ZMod p) :
    Matrix (ZMod R) (rowOdd p R A u) K2 :=
  Matrix.of fun y z => ζ2 ^ (-((z.val.cast : ℤ) * (y.cast : ℤ)))

def Dmat (p m R : ℕ) (B : J → ℤ) (x : ZMod m) (t : ZMod p) :
    Matrix (ZMod R) (ZMod R) K2 :=
  Matrix.diagonal fun y => if y ∈ colSet p m R B x t then 1 else 0

omit [Fintype I] in
lemma evalMat_lowBlock_eq_UDU [NeZero R] {b : ℕ} (hb : b ≠ 0) (hdvd : R ∣ b)
    {ζ2 : K2} (hζ2 : IsPrimitiveRoot ζ2 R)
    (hsB : Sep (p * m * R) B) (hpmR : (p * m).Coprime R)
    (A : I → ℤ) (u : ZMod p) (x : ZMod m) (t : ZMod p) :
    evalMat ζ2 (polyLowBlock b A B u (assemble x t)) =
      Umat R ζ2 A u * Dmat p m R B x t * UDual R ζ2 A u := by
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hζ2_ne : ζ2 ≠ 0 := hζ2.ne_zero hR_ne
  rw [evalMat_polyLowBlock hb hR_ne hdvd hζ2]
  ext i i'
  simp only [Matrix.of_apply, block_sum, Matrix.mul_apply, Umat, UDual, Dmat,
    Matrix.diagonal_apply]
  have hinner : ∀ y₁ : ZMod R,
      (∑ y₂ : ZMod R, ζ2 ^ (A i.val * (y₂.cast : ℤ)) *
        (if y₂ = y₁ then if y₂ ∈ colSet p m R B x t then (1 : K2) else 0 else 0)) *
          ζ2 ^ (-(A i'.val * (y₁.cast : ℤ))) =
        if y₁ ∈ colSet p m R B x t then ζ2 ^ ((A i.val - A i'.val) * (y₁.cast : ℤ)) else 0 := by
    intro y₁
    rw [Finset.sum_eq_single y₁]
    · simp only [ ↓reduceIte]
      split_ifs
      · rw [mul_one, ← zpow_add₀ hζ2_ne]; congr 1; ring
      · rw [mul_zero, zero_mul]
    · intro y₂ _ hne; simp [hne]
    · simp
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [colSet, Finset.sum_image
    (by intro j₁ _ j₂ _ he; exact col_res_inj hsB hpmR (assemble x t) he)]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply phase_eq hζ2 hR_ne
  have hBj : (R : ℤ) ∣ B j.val - ((B j.val : ZMod R).cast : ℤ) := by
    rw [same_iff, ZMod.intCast_zmod_cast]
  convert dvd_mul_of_dvd_right hBj (A i.val - A i'.val) using 1
  ring

lemma UDual_mul_Umat_eq_VDual_mul_Vmat [NeZero R] {ζ2 : K2}
    (hζ2 : IsPrimitiveRoot ζ2 R) (A : I → ℤ) (u : ZMod p) :
    UDual R ζ2 A u * Umat R ζ2 A u = VDual R ζ2 A u * Vmat R ζ2 A u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hζ2_ne : ζ2 ≠ 0 := hζ2.ne_zero hR_ne
  ext y₁ y₂
  simp only [Matrix.mul_apply, UDual, Umat, VDual, Vmat, Matrix.of_apply]
  have hlhs : (∑ i : Class p A u,
      ζ2 ^ (-(A i.val * (y₁.cast : ℤ))) * ζ2 ^ (A i.val * (y₂.cast : ℤ))) =
      ∑ z : ZMod R, (rowFiberCount p R A u z : K2) *
        ζ2 ^ ((z.cast : ℤ) * ((y₂.cast : ℤ) - y₁.cast)) := by
    rw [← Fintype.sum_fiberwise (fun i : Class p A u => (A i.val : ZMod R))]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hconst : ∀ i : {i : Class p A u // (A i.val : ZMod R) = z},
        ζ2 ^ (-(A i.val.val * (y₁.cast : ℤ))) * ζ2 ^ (A i.val.val * (y₂.cast : ℤ)) =
          ζ2 ^ ((z.cast : ℤ) * ((y₂.cast : ℤ) - y₁.cast)) := by
      intro i
      rw [← zpow_add₀ hζ2_ne]
      apply phase_eq hζ2 hR_ne
      have hi : (R : ℤ) ∣ A i.val.val - (z.cast : ℤ) := by
        rw [same_iff, i.property, ZMod.intCast_zmod_cast]
      convert dvd_mul_of_dvd_left hi ((y₂.cast : ℤ) - y₁.cast) using 1
      ring
    rw [Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rfl
  rw [hlhs]
  have hrhs : (∑ z : rowOdd p R A u,
      ζ2 ^ (-((z.val.cast : ℤ) * (y₁.cast : ℤ))) * ζ2 ^ ((z.val.cast : ℤ) * (y₂.cast : ℤ))) =
      ∑ z ∈ rowOdd p R A u, ζ2 ^ ((z.cast : ℤ) * ((y₂.cast : ℤ) - y₁.cast)) := by
    rw [← Finset.sum_coe_sort (rowOdd p R A u)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← zpow_add₀ hζ2_ne]
    congr 1
    ring
  rw [hrhs, rowOdd, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases ho_z : Odd (rowFiberCount p R A u z)
  · simp [ho_z, odd_cast_char2 ho_z]
  · simp [ho_z, even_cast_char2 ho_z]

lemma Vmat_mul_VDual [NeZero R] (hR_odd : Odd R) {ζ2 : K2}
    (hζ2 : IsPrimitiveRoot ζ2 R) (A : I → ℤ) (u : ZMod p) :
    Vmat R ζ2 A u * VDual R ζ2 A u = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hζ2_ne : ζ2 ≠ 0 := hζ2.ne_zero hR_ne
  ext z₁ z₂
  simp only [Matrix.mul_apply, Vmat, VDual, Matrix.of_apply, Matrix.one_apply]
  let δ : ℤ := (z₁.val.cast : ℤ) - z₂.val.cast
  have hcongr : (∑ y : ZMod R,
      ζ2 ^ ((z₁.val.cast : ℤ) * (y.cast : ℤ)) *
        ζ2 ^ (-((z₂.val.cast : ℤ) * (y.cast : ℤ)))) =
      ∑ y : ZMod R, ζ2 ^ (δ * (y.cast : ℤ)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← zpow_add₀ hζ2_ne]
    congr 1
    dsimp [δ]
    ring
  rw [hcongr]
  by_cases heq : z₁ = z₂
  · subst heq
    have h0 : δ = 0 := sub_self _
    simp [h0, ZMod.card, odd_cast_char2 hR_odd]
  · simp only [heq, ↓reduceIte]
    have hz_ne : z₁.val ≠ z₂.val := fun h => heq (Subtype.ext h)
    have hndvd : ¬ (R : ℤ) ∣ δ := fun hd => hz_ne (cast_sep R hd)
    have hζδ : ζ2 ^ δ ≠ 1 := fun h1 => hndvd ((root_eq hζ2 δ).mp h1)
    let S := ∑ y : ZMod R, ζ2 ^ (δ * (y.cast : ℤ))
    change S = 0
    have hshift : S = ζ2 ^ δ * S := by
      calc
        S = ∑ y : ZMod R, ζ2 ^ (δ * (((y + 1 : ZMod R).cast : ℤ))) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod R))
              (fun y : ZMod R => ζ2 ^ (δ * (y.cast : ℤ)))).symm
        _ = ∑ y : ZMod R, ζ2 ^ δ * ζ2 ^ (δ * (y.cast : ℤ)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← zpow_add₀ hζ2_ne]
            apply phase_eq hζ2 hR_ne
            have hy1 : (R : ℤ) ∣ (((y + 1 : ZMod R).cast : ℤ) - ((y.cast : ℤ) + 1)) := by
              rw [same_iff]
              push_cast
              simp
            convert dvd_mul_of_dvd_right hy1 δ using 1
            ring
        _ = ζ2 ^ δ * S := by rw [← Finset.mul_sum]
    have hmul0 : (ζ2 ^ δ - 1) * S = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζδ)

def Lmat (R : ℕ) [NeZero R] (ζ2 : K2) (A : I → ℤ) (u : ZMod p) :
    Matrix (rowOdd p R A u) (Class p A u) K2 :=
  Vmat R ζ2 A u * UDual R ζ2 A u

def Rmat (R : ℕ) [NeZero R] (ζ2 : K2) (A : I → ℤ) (u : ZMod p) :
    Matrix (Class p A u) (rowOdd p R A u) K2 :=
  Umat R ζ2 A u * VDual R ζ2 A u

def Wtilde (p m R : ℕ) [NeZero R] (ζ2 : K2) (A : I → ℤ) (B : J → ℤ)
    (u : ZMod p) (x : ZMod m) (t : ZMod p) :
    Matrix (rowOdd p R A u) (rowOdd p R A u) K2 :=
  Vmat R ζ2 A u * Dmat p m R B x t * VDual R ζ2 A u

lemma Lmat_mul_U_Rmat [NeZero R] (hR_odd : Odd R) {ζ2 : K2}
    (hζ2 : IsPrimitiveRoot ζ2 R) (A : I → ℤ) (u : ZMod p)
    (C : Matrix (ZMod R) (ZMod R) K2) :
    Lmat R ζ2 A u * (Umat R ζ2 A u * C * UDual R ζ2 A u) * Rmat R ζ2 A u =
      Vmat R ζ2 A u * C * VDual R ζ2 A u := by
  dsimp [Lmat, Rmat]
  have hUU := UDual_mul_Umat_eq_VDual_mul_Vmat hζ2 A u
  have hVV := Vmat_mul_VDual hR_odd hζ2 A u
  calc
    (Vmat R ζ2 A u * UDual R ζ2 A u) * (Umat R ζ2 A u * C * UDual R ζ2 A u) *
        (Umat R ζ2 A u * VDual R ζ2 A u)
      = Vmat R ζ2 A u * (UDual R ζ2 A u * Umat R ζ2 A u) * C *
          (UDual R ζ2 A u * Umat R ζ2 A u) * VDual R ζ2 A u := by
          simp only [Matrix.mul_assoc]
    _ = (Vmat R ζ2 A u * VDual R ζ2 A u) * (Vmat R ζ2 A u * C * VDual R ζ2 A u) *
          (Vmat R ζ2 A u * VDual R ζ2 A u) := by
          rw [hUU]
          simp only [Matrix.mul_assoc]
    _ = Vmat R ζ2 A u * C * VDual R ζ2 A u := by
          rw [hVV, Matrix.one_mul, Matrix.mul_one]

lemma sandwich_mul [NeZero R] (hR_odd : Odd R) {ζ2 : K2}
    (hζ2 : IsPrimitiveRoot ζ2 R) (A : I → ℤ) (u : ZMod p)
    {X Y : Matrix (Class p A u) (Class p A u) K2}
    {C₁ C₂ : Matrix (ZMod R) (ZMod R) K2}
    (hX : X = Umat R ζ2 A u * C₁ * UDual R ζ2 A u)
    (hY : Y = Umat R ζ2 A u * C₂ * UDual R ζ2 A u) :
    (Lmat R ζ2 A u * X * Rmat R ζ2 A u) * (Lmat R ζ2 A u * Y * Rmat R ζ2 A u) =
      Lmat R ζ2 A u * (X * Y) * Rmat R ζ2 A u := by
  subst hX hY
  have hXY : (Umat R ζ2 A u * C₁ * UDual R ζ2 A u) * (Umat R ζ2 A u * C₂ * UDual R ζ2 A u) =
      Umat R ζ2 A u * (C₁ * (UDual R ζ2 A u * Umat R ζ2 A u) * C₂) * UDual R ζ2 A u := by
    simp only [Matrix.mul_assoc]
  rw [Lmat_mul_U_Rmat hR_odd hζ2, Lmat_mul_U_Rmat hR_odd hζ2, hXY,
    Lmat_mul_U_Rmat hR_odd hζ2, UDual_mul_Umat_eq_VDual_mul_Vmat hζ2 A u]
  simp only [Matrix.mul_assoc]

lemma rank_le_sandwich_of_idempotent [NeZero R] (hR_odd : Odd R) {ζ2 : K2}
    (hζ2 : IsPrimitiveRoot ζ2 R) (A : I → ℤ) (u : ZMod p)
    {X : Matrix (Class p A u) (Class p A u) K2}
    {C : Matrix (ZMod R) (ZMod R) K2}
    (hX : X = Umat R ζ2 A u * C * UDual R ζ2 A u) (hidem : X * X = X) :
    X.rank ≤ (Lmat R ζ2 A u * X * Rmat R ζ2 A u).rank := by
  have hfact : X = (Umat R ζ2 A u * C * VDual R ζ2 A u) *
      (Lmat R ζ2 A u * X * Rmat R ζ2 A u) * (Vmat R ζ2 A u * C * UDual R ζ2 A u) := by
    calc
      X = X * X * X := by rw [hidem, hidem]
      _ = (Umat R ζ2 A u * C * UDual R ζ2 A u) * (Umat R ζ2 A u * C * UDual R ζ2 A u) *
            (Umat R ζ2 A u * C * UDual R ζ2 A u) := by rw [hX]
      _ = Umat R ζ2 A u * C * (UDual R ζ2 A u * Umat R ζ2 A u) * C *
            (UDual R ζ2 A u * Umat R ζ2 A u) * C * UDual R ζ2 A u := by
            simp only [Matrix.mul_assoc]
      _ = (Umat R ζ2 A u * C * VDual R ζ2 A u) * (Vmat R ζ2 A u * C * VDual R ζ2 A u) *
            (Vmat R ζ2 A u * C * UDual R ζ2 A u) := by
            rw [UDual_mul_Umat_eq_VDual_mul_Vmat hζ2 A u]
            simp only [Matrix.mul_assoc]
      _ = (Umat R ζ2 A u * C * VDual R ζ2 A u) *
            (Lmat R ζ2 A u * X * Rmat R ζ2 A u) * (Vmat R ζ2 A u * C * UDual R ζ2 A u) := by
            rw [hX, Lmat_mul_U_Rmat hR_odd hζ2]
  calc
    X.rank = ((Umat R ζ2 A u * C * VDual R ζ2 A u) *
        (Lmat R ζ2 A u * X * Rmat R ζ2 A u) * (Vmat R ζ2 A u * C * UDual R ζ2 A u)).rank := by
        rw [← hfact]
    _ ≤ ((Umat R ζ2 A u * C * VDual R ζ2 A u) * (Lmat R ζ2 A u * X * Rmat R ζ2 A u)).rank :=
        Matrix.rank_mul_le_left _ _
    _ ≤ (Lmat R ζ2 A u * X * Rmat R ζ2 A u).rank :=
        Matrix.rank_mul_le_right _ _

lemma Wtilde_apply_block [NeZero R] {ζ2 : K2} (hζ2 : IsPrimitiveRoot ζ2 R)
    (hsB : Sep (p * m * R) B) (hpmR : (p * m).Coprime R)
    (A : I → ℤ) (u : ZMod p) (x : ZMod m) (t : ZMod p)
    (z₁ z₂ : rowOdd p R A u) :
    Wtilde p m R ζ2 A B u x t z₁ z₂ =
      block ζ2 (p * m) B (assemble x t) ((z₁.val.cast : ℤ) - z₂.val.cast) := by
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hζ2_ne : ζ2 ≠ 0 := hζ2.ne_zero hR_ne
  simp only [Wtilde, Vmat, VDual, Dmat, Matrix.mul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, block_sum]
  have hinner : ∀ y₁ : ZMod R,
      (∑ y₂ : ZMod R, ζ2 ^ ((z₁.val.cast : ℤ) * (y₂.cast : ℤ)) *
        (if y₂ = y₁ then if y₂ ∈ colSet p m R B x t then (1 : K2) else 0 else 0)) *
          ζ2 ^ (-((z₂.val.cast : ℤ) * (y₁.cast : ℤ))) =
        if y₁ ∈ colSet p m R B x t then
          ζ2 ^ (((z₁.val.cast : ℤ) - z₂.val.cast) * (y₁.cast : ℤ)) else 0 := by
    intro y₁
    rw [Finset.sum_eq_single y₁]
    · simp only [↓reduceIte]
      split_ifs
      · rw [mul_one, ← zpow_add₀ hζ2_ne]; congr 1; ring
      · rw [mul_zero, zero_mul]
    · intro y₂ _ hne; simp [hne]
    · simp
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [colSet, Finset.sum_image
    (by intro j₁ _ j₂ _ he; exact col_res_inj hsB hpmR (assemble x t) he)]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply phase_eq hζ2 hR_ne
  have hBj : (R : ℤ) ∣ ((B j.val : ZMod R).cast : ℤ) - B j.val := by
    rw [same_iff, ZMod.intCast_zmod_cast]
  convert dvd_mul_of_dvd_right hBj ((z₁.val.cast : ℤ) - z₂.val.cast) using 1
  ring

lemma Wtilde_eq_on_shared [NeZero p] [NeZero m] [NeZero R]
    (hK : Pair K2 (p * m * R) A B)
    (hp : p.Prime) (hm : m = p ^ n) (hR_cop : p.Coprime R)
    {c_R : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c_R) (hdR : (R : ℤ) ∣ c_R - 1)
    {z_root : K2} (hz : IsPrimitiveRoot z_root (p * m * R))
    (u : ZMod p) (x : ZMod m) (t s : ZMod p)
    (z₁ z₂ : rowOdd p R A u) (hz₂ : z₂.val ∈ sharedRows p R A) :
    Wtilde p m R (z_root ^ c_R) A B u x t z₁ z₂ =
      Wtilde p m R (z_root ^ c_R) A B u x s z₁ z₂ := by
  have hR_ne : R ≠ 0 := NeZero.ne R
  have hζ2 : IsPrimitiveRoot (z_root ^ c_R) R := isPrimitiveRoot_strip hK.pos hs hdR hz
  have hpmR_cop : (p * m).Coprime R := prime_step hR_cop hm
  obtain ⟨v, hvu, hz₂_v⟩ := exists_other_low_of_mem_shared hz₂ u
  obtain ⟨i₁, hi₁⟩ := exists_elem_of_mem_rowOdd z₁.property
  obtain ⟨i₂, hi₂⟩ := exists_elem_of_mem_rowOdd hz₂_v
  have hblk_eq : ∀ r : ZMod p,
      Wtilde p m R (z_root ^ c_R) A B u x r z₁ z₂ =
        block (z_root ^ c_R) (p * m) B (assemble x r) (A i₁.val - A i₂.val) := by
    intro r
    rw [Wtilde_apply_block hζ2 hK.flip.sep hpmR_cop, block_sum, block_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply phase_eq hζ2 hR_ne
    have hmod : (R : ℤ) ∣ ((z₁.val.cast : ℤ) - z₂.val.cast) - (A i₁.val - A i₂.val) := by
      rw [same_iff]
      push_cast
      rw [hi₁, hi₂]
    convert dvd_mul_of_dvd_left hmod (B j.val) using 1
    ring
  rw [hblk_eq t, hblk_eq s]
  have hnp : ¬ (p : ℤ) ∣ A i₁.val - A i₂.val := by
    rw [same_iff, i₁.property, i₂.property]
    exact hvu.symm
  exact hK.cross hp hm hR_cop hs hdR hz (assembled x t s) hnp

end RowFactorizationK2

section EqualLowQuadraticLock

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

def polyKsum (b : ℕ) [NeZero p] [NeZero m] (A : I → ℤ) (B : J → ℤ)
    (u : ZMod p) (x : ZMod m) : Matrix (Class p A u) (Class p A u) ℤ[X] :=
  ∑ t : ZMod p, polyK b A B u x t

lemma eq_of_add_eq_zero_char2 {α β : K2} (h : α + β = 0) : α = β := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : K2) = 0 := CharP.cast_eq_zero K2 2
  linear_combination h - β * h2

lemma matrix_sub_eq_add_char2 {m₁ m₂ : Type} (X Y : Matrix m₁ m₂ K2) :
    X - Y = X + Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext i j
  exact sub_eq_add_char2 (X i j) (Y i j)

lemma Pair.row_rank_bounds [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    {c : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c) (hd : ((2 ^ a * R : ℕ) : ℤ) ∣ c - 1)
    {w : ℂ} (hw : IsPrimitiveRoot w (p * m * (2 ^ a * R)))
    (u : ZMod p) (x : ZMod m) :
    ((evalMat (w ^ c) (polyQ (2 ^ a * R) A B u x)).rank +
        ∑ t : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank ≤
      (rowOdd p R A u).card) ∧
    (∑ t : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank ≤
      (exclRows p R A u).card) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have h2R : (2 : ℕ).Coprime R := Nat.coprime_two_left.mpr hR_odd
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hb_cop : p.Coprime (2 ^ a * R) := (h2p.symm.pow_right a).mul_right hR_cop
  have hk2 : ¬ 2 ∣ Fintype.card J := by
    rw [← h.card]; exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hk_odd)
  have hK : Pair K2 (p * m * R) A B := h.reduced rfl h2R h2p hm hk2
  have hpmR_cop : (p * m).Coprime R := prime_step hR_cop hm
  obtain ⟨c_R, hs_R, hd_R⟩ := splitter hpmR_cop
  have : NeZero ((p * m * R : ℕ) : K2) := ⟨hK.modulus⟩
  obtain ⟨z_root, hz_root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K2 (p * m * R)
  let ζ2 : K2 := z_root ^ c_R
  have hζ2 : IsPrimitiveRoot ζ2 R := isPrimitiveRoot_strip hK.pos hs_R hd_R hz_root
  have hb_pos : 0 < 2 ^ a * R := Nat.pos_of_mul_pos_left h.pos
  have hb_ne : 2 ^ a * R ≠ 0 := hb_pos.ne'
  have hζC : IsPrimitiveRoot (w ^ c) (2 ^ a * R) := isPrimitiveRoot_strip h.pos hs hd hw
  have hR_K2 : (R : K2) ≠ 0 := by rw [odd_cast_char2 hR_odd]; exact one_ne_zero
  have hkC : (Fintype.card I : ℂ) ≠ 0 := by rw [h.card]; exact h.size
  have hkK2 : (Fintype.card I : K2) ≠ 0 := by rw [odd_cast_char2 hk_odd]; exact one_ne_zero
  have hk2C : (((Fintype.card I ^ 2 : ℕ) : ℂ)) ≠ 0 := by push_cast; exact pow_ne_zero 2 hkC
  have hk2_K2 : (((Fintype.card I ^ 2 : ℕ) : K2)) = 1 := odd_cast_char2 (hk_odd.pow)
  have hp_K2 : (p : K2) = 1 := odd_cast_char2 (hp.odd_of_ne_two ho.ne')
  have hp2_K2 : (((p ^ 2 : ℕ) : K2)) = 1 := odd_cast_char2 ((hp.odd_of_ne_two ho.ne').pow)
  have hop := h.outer_projectors hp ho hm hb_cop hs hd hw u x
  -- Rank specialization for S and Ksum
  have hS_rank : (evalMat ζ2 (polyS (2 ^ a * R) A B u x)).rank =
      (evalMat (w ^ c) (polyS (2 ^ a * R) A B u x)).rank :=
    specialize_rank hb_pos hR_K2 hζC (polyS (2 ^ a * R) A B u x) hkC hkK2 hop.2.2.2.2.2.1 hζ2
  let Ksum_C := evalMat (w ^ c) (polyKsum (2 ^ a * R) A B u x)
  have hKsum_eq_C : Ksum_C =
      ∑ t : ZMod p, evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t) := by
    dsimp [Ksum_C, polyKsum]; rw [evalMat_sum]
  have hKsum_idem_C : Ksum_C * Ksum_C = (((Fintype.card I ^ 2 : ℕ) : ℂ)) • Ksum_C := by
    rw [hKsum_eq_C, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single t]
    · exact hop.2.2.1 t
    · intro s _ hst; exact hop.2.2.2.2.1 t s hst.symm
    · simp
  have hKsum_rank_C : Ksum_C.rank =
      ∑ t : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank := by
    have htr1 := scaled_idempotent_trace Ksum_C hk2C hKsum_idem_C
    have htr2 : Ksum_C.trace =
        (∑ t : ZMod p, ((evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank : ℂ)) *
          (((Fintype.card I ^ 2 : ℕ) : ℂ)) := by
      rw [hKsum_eq_C, Matrix.trace_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ =>
        scaled_idempotent_trace _ hk2C (hop.2.2.1 t)
    exact_mod_cast mul_right_cancel₀ hk2C (htr1.symm.trans htr2)
  let Ksum₂ := evalMat ζ2 (polyKsum (2 ^ a * R) A B u x)
  have hKsum_rank : Ksum₂.rank = Ksum_C.rank :=
    specialize_rank hb_pos hR_K2 hζC (polyKsum (2 ^ a * R) A B u x) hkC hkK2 hKsum_idem_C hζ2
  -- Idempotence and orthogonality over K2
  let S₂ := evalMat ζ2 (polyS (2 ^ a * R) A B u x)
  have hS₂_idem : S₂ * S₂ = S₂ := by
    have he := specialize_mat hb_pos hR_K2 hζC
      (P := polyS (2 ^ a * R) A B u x * polyS (2 ^ a * R) A B u x)
      (Q := (Fintype.card I ^ 2) • polyS (2 ^ a * R) A B u x)
      (by rw [evalMat_mul, evalMat_nsmul]; exact hop.2.2.2.2.2.1) hζ2
    dsimp [S₂]; rw [← evalMat_mul, he, evalMat_nsmul, hk2_K2, one_smul]
  have hKsum₂_idem : Ksum₂ * Ksum₂ = Ksum₂ := by
    have he := specialize_mat hb_pos hR_K2 hζC
      (P := polyKsum (2 ^ a * R) A B u x * polyKsum (2 ^ a * R) A B u x)
      (Q := (Fintype.card I ^ 2) • polyKsum (2 ^ a * R) A B u x)
      (by rw [evalMat_mul, evalMat_nsmul]; exact hKsum_idem_C) hζ2
    dsimp [Ksum₂]; rw [← evalMat_mul, he, evalMat_nsmul, hk2_K2, one_smul]
  let K₂ := fun t : ZMod p => evalMat ζ2 (polyK (2 ^ a * R) A B u x t)
  have hK₂_idem : ∀ t : ZMod p, K₂ t * K₂ t = K₂ t := by
    intro t
    have he := specialize_mat hb_pos hR_K2 hζC
      (P := polyK (2 ^ a * R) A B u x t * polyK (2 ^ a * R) A B u x t)
      (Q := (Fintype.card I ^ 2) • polyK (2 ^ a * R) A B u x t)
      (by rw [evalMat_mul, evalMat_nsmul]; exact hop.2.2.1 t) hζ2
    dsimp [K₂]; rw [← evalMat_mul, he, evalMat_nsmul, hk2_K2, one_smul]
  have hK₂_ortho : ∀ t s : ZMod p, t ≠ s → K₂ t * K₂ s = 0 := by
    intro t s hts
    have he := specialize_mat hb_pos hR_K2 hζC
      (P := polyK (2 ^ a * R) A B u x t * polyK (2 ^ a * R) A B u x s)
      (Q := 0)
      (by rw [evalMat_mul, hop.2.2.2.2.1 t s hts]; ext; simp [evalMat]) hζ2
    dsimp [K₂]; rw [← evalMat_mul, he]; ext; simp [evalMat]
  -- U * C * UDual representations
  let W₂ := fun t : ZMod p => evalMat ζ2 (polyLowBlock (2 ^ a * R) A B u (assemble x t))
  have hW₂_eq : ∀ t : ZMod p, W₂ t = Umat R ζ2 A u * Dmat p m R B x t * UDual R ζ2 A u :=
    fun t => evalMat_lowBlock_eq_UDU hb_ne (dvd_mul_left R (2 ^ a)) hζ2 hK.flip.sep hpmR_cop A u x t
  let Q₂ := evalMat ζ2 (polyQ (2 ^ a * R) A B u x)
  let C_Q : Matrix (ZMod R) (ZMod R) K2 :=
    Dmat p m R B x 0 * (UDual R ζ2 A u * Umat R ζ2 A u) * Dmat p m R B x 1
  have hQ₂_W : Q₂ = W₂ 0 * W₂ 1 := by
    dsimp [Q₂, polyQ, W₂]; rw [evalMat_nsmul, evalMat_mul, hp2_K2, one_smul]
  have hQ₂_U : Q₂ = Umat R ζ2 A u * C_Q * UDual R ζ2 A u := by
    rw [hQ₂_W, hW₂_eq 0, hW₂_eq 1]; dsimp [C_Q]; simp only [Matrix.mul_assoc]
  let C_K := fun t : ZMod p => Dmat p m R B x t + C_Q
  have hK₂_W : ∀ t : ZMod p, K₂ t = W₂ t + Q₂ := by
    intro t
    dsimp [K₂, polyK, W₂]
    rw [evalMat_sub, evalMat_nsmul, evalMat_nsmul, evalMat_mul,
      odd_cast_char2 hk_odd, hp_K2, one_smul, one_smul, matrix_sub_eq_add_char2, hQ₂_W]
  have hK₂_U : ∀ t : ZMod p, K₂ t = Umat R ζ2 A u * C_K t * UDual R ζ2 A u := by
    intro t
    rw [hK₂_W t, hW₂_eq t, hQ₂_U]
    dsimp [C_K]
    rw [Matrix.mul_add, Matrix.add_mul]
  have hKsum₂_eq : Ksum₂ = ∑ t : ZMod p, K₂ t := by
    dsimp [Ksum₂, polyKsum, K₂]; rw [evalMat_sum]
  have hKsum₂_U : Ksum₂ = Umat R ζ2 A u * (∑ t : ZMod p, C_K t) * UDual R ζ2 A u := by
    rw [hKsum₂_eq, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun t _ => hK₂_U t
  have hS₂_U : S₂ = Umat R ζ2 A u * (C_Q + ∑ t : ZMod p, C_K t) * UDual R ζ2 A u := by
    have hS₂_eq : S₂ = Q₂ + Ksum₂ := by
      dsimp [S₂, polyS, Q₂]; rw [evalMat_add, evalMat_sum, hKsum₂_eq]
    rw [hS₂_eq, hQ₂_U, hKsum₂_U, Matrix.mul_add, Matrix.add_mul]
  have hbound1 : (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u x)).rank +
      ∑ t : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank ≤
      (rowOdd p R A u).card := by
    rw [← hop.2.2.2.2.2.2.2, ← hS_rank]
    calc
      S₂.rank ≤ (Lmat R ζ2 A u * S₂ * Rmat R ζ2 A u).rank :=
        rank_le_sandwich_of_idempotent hR_odd hζ2 A u hS₂_U hS₂_idem
      _ ≤ Fintype.card (rowOdd p R A u) := Matrix.rank_le_card_width _
      _ = (rowOdd p R A u).card := Fintype.card_coe _
  refine ⟨hbound1, ?_⟩
  -- Exclusive row support bound on Lmat * Ksum₂ * Rmat
  let Ktilde := fun t : ZMod p => Lmat R ζ2 A u * K₂ t * Rmat R ζ2 A u
  have hKtilde_sum : Lmat R ζ2 A u * Ksum₂ * Rmat R ζ2 A u = ∑ t : ZMod p, Ktilde t := by
    rw [hKsum₂_eq, Matrix.mul_sum, Matrix.sum_mul]
  have hKtilde_idem : ∀ t : ZMod p, Ktilde t * Ktilde t = Ktilde t := by
    intro t
    dsimp [Ktilde]
    rw [sandwich_mul hR_odd hζ2 A u (hK₂_U t) (hK₂_U t), hK₂_idem t]
  have hKtilde_ortho : ∀ t s : ZMod p, t ≠ s → Ktilde t * Ktilde s = 0 := by
    intro t s hts
    dsimp [Ktilde]
    rw [sandwich_mul hR_odd hζ2 A u (hK₂_U t) (hK₂_U s), hK₂_ortho t s hts,
      Matrix.mul_zero, Matrix.zero_mul]
  have hKtilde_add : ∀ t s : ZMod p,
      Ktilde t + Ktilde s = Wtilde p m R ζ2 A B u x t + Wtilde p m R ζ2 A B u x s := by
    intro t s
    have hK_add : K₂ t + K₂ s = W₂ t + W₂ s := by
      rw [hK₂_W t, hK₂_W s]
      calc
        (W₂ t + Q₂) + (W₂ s + Q₂) = (W₂ t + W₂ s) + (Q₂ + Q₂) := by abel
        _ = (W₂ t + W₂ s) + (Q₂ - Q₂) := by rw [← matrix_sub_eq_add_char2 Q₂ Q₂]
        _ = W₂ t + W₂ s := by rw [sub_self, add_zero]
    have h1 : Ktilde t + Ktilde s = Lmat R ζ2 A u * (K₂ t + K₂ s) * Rmat R ζ2 A u := by
      dsimp [Ktilde]; rw [Matrix.mul_add, Matrix.add_mul]
    rw [h1, hK_add, Matrix.mul_add, Matrix.add_mul, hW₂_eq t, hW₂_eq s,
      Lmat_mul_U_Rmat hR_odd hζ2, Lmat_mul_U_Rmat hR_odd hζ2]
    rfl
  let S_excl : Finset (rowOdd p R A u) :=
    univ.filter fun z => z.val ∈ exclRows p R A u
  have hS_excl_card : S_excl.card = (exclRows p R A u).card := by
    have himg : S_excl.image Subtype.val = exclRows p R A u := by
      ext z
      simp only [S_excl, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨z', hz', rfl⟩; exact hz'
      · intro hz
        have hodd : z ∈ rowOdd p R A u := (mem_filter.mp hz).1
        exact ⟨⟨z, hodd⟩, hz, rfl⟩
    rw [← himg, card_image_of_injective S_excl Subtype.val_injective]
  have hzero_outside : ∀ z₂ : rowOdd p R A u, z₂ ∉ S_excl →
      ∀ z₁ : rowOdd p R A u, (Lmat R ζ2 A u * Ksum₂ * Rmat R ζ2 A u) z₁ z₂ = 0 := by
    intro z₂ hz₂ z₁
    have hnot_excl : z₂.val ∉ exclRows p R A u := by
      simpa [S_excl] using hz₂
    have hz₂_sh : z₂.val ∈ sharedRows p R A := mem_shared_of_not_excl z₂.property hnot_excl
    rw [hKtilde_sum, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    let s : ZMod p := t + 1
    have hst : s ≠ t := by
      intro he
      have h1 : (1 : ZMod p) = 0 := by
        dsimp [s] at he
        linear_combination he
      exact one_ne_zero h1
    have hcol_eq : ∀ z₃ : rowOdd p R A u, Ktilde t z₃ z₂ = Ktilde s z₃ z₂ := by
      intro z₃
      have hW_eq := Wtilde_eq_on_shared hK hp hm hR_cop hs_R hd_R hz_root u x t s z₃ z₂ hz₂_sh
      have hadd0 : Ktilde t z₃ z₂ + Ktilde s z₃ z₂ = 0 := by
        change (Ktilde t + Ktilde s) z₃ z₂ = 0
        rw [hKtilde_add t s, Matrix.add_apply, hW_eq, ← sub_eq_add_char2, sub_self]
      exact eq_of_add_eq_zero_char2 hadd0
    calc
      Ktilde t z₁ z₂ = (Ktilde t * Ktilde t) z₁ z₂ := by rw [hKtilde_idem t]
      _ = ∑ z₃ : rowOdd p R A u, Ktilde t z₁ z₃ * Ktilde t z₃ z₂ := by
          rw [Matrix.mul_apply]
      _ = ∑ z₃ : rowOdd p R A u, Ktilde t z₁ z₃ * Ktilde s z₃ z₂ :=
          Finset.sum_congr rfl fun z₃ _ => by rw [hcol_eq z₃]
      _ = (Ktilde t * Ktilde s) z₁ z₂ := by rw [Matrix.mul_apply]
      _ = 0 := by rw [hKtilde_ortho t s hst.symm]; rfl
  rw [← hKsum_rank_C, ← hKsum_rank, ← hS_excl_card]
  exact le_trans (rank_le_sandwich_of_idempotent hR_odd hζ2 A u hKsum₂_U hKsum₂_idem)
    (rank_le_card_support _ S_excl hzero_outside)

lemma matrix_eq_zero_of_rank_zero {F : Type} [Field F] {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β F) (h0 : M.rank = 0) : M = 0 := by
  rw [Matrix.rank] at h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
  ext i j
  have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (α → F)) := by
    rw [← hbot]
    exact LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
  rw [Submodule.mem_bot] at hmem
  have hij : M.mulVecLin (Pi.single j 1) i = 0 := congrFun hmem i
  dsimp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hij
  rw [Finset.sum_eq_single j] at hij
  · simpa using hij
  · intro b _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

lemma Pair.quadratic_lock [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    (hR_lt : R < p ^ 2)
    (hk_gt : m * (R + p) ^ 2 < 4 * p * Fintype.card I) :
    AllLow p A ∧
      (∀ u : ZMod p, p * Fintype.card (Class p A u) = Fintype.card I) ∧
      EvenHigh p m B ∧
      ∀ {c : ℤ}, ((p * m : ℕ) : ℤ) ∣ c → ((2 ^ a * R : ℕ) : ℤ) ∣ c - 1 →
        ∀ {w : ℂ}, IsPrimitiveRoot w (p * m * (2 ^ a * R)) →
          ∀ (u : ZMod p) (x : ZMod m) (t s : ZMod p),
            lowBlock (w ^ c) A B u (assemble x t) =
              lowBlock (w ^ c) A B u (assemble x s) := by
  have h4pR : 4 * p * R ≤ (R + p) ^ 2 := by
    have hsq : ((R : ℤ) - p) ^ 2 ≥ 0 := sq_nonneg _
    zify; nlinarith
  have ha : AllLow p A := by
    by_contra hna
    have hle := h.not_allLow_bound hp ho hm hR_odd hR_cop hk_odd hna
    have h1 : 4 * p * Fintype.card I ≤ 4 * p * (m * R) := Nat.mul_le_mul_left _ hle
    have h2 : 4 * p * (m * R) ≤ m * (R + p) ^ 2 := by
      calc
        4 * p * (m * R) = m * (4 * p * R) := by ring
        _ ≤ m * (R + p) ^ 2 := Nat.mul_le_mul_left m h4pR
    omega
  have heq_low : ∀ u : ZMod p, p * Fintype.card (Class p A u) = Fintype.card I := by
    have hall : ∀ u₁ u₂ : ZMod p,
        Fintype.card (Class p A u₁) = Fintype.card (Class p A u₂) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨u₁, u₂, hne⟩ := hnot
      have hle := h.unequal_low_bound hp ho hm hR_odd hR_cop hk_odd ⟨u₁, u₂, hne⟩
      omega
    intro u
    have hI : Fintype.card I = ∑ v : ZMod p, Fintype.card (Class p A v) := by
      rw [← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p)))]
    rw [hI, Finset.sum_congr rfl fun v _ => hall v u]
    simp [ZMod.card]
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hb_cop : p.Coprime (2 ^ a * R) := (h2p.symm.pow_right a).mul_right hR_cop
  have hk_pos : 0 < Fintype.card I := Odd.pos hk_odd
  have hchild_formula : ∀ {c : ℤ} (hs : ((p * m : ℕ) : ℤ) ∣ c)
      (hd : ((2 ^ a * R : ℕ) : ℤ) ∣ c - 1)
      {w : ℂ} (hw : IsPrimitiveRoot w (p * m * (2 ^ a * R)))
      (u : ZMod p) (x : ZMod m) (t : ZMod p),
      Fintype.card (Class (p * m) B (assemble x t)) =
        (evalMat (w ^ c) (polyQ (2 ^ a * R) A B u x)).rank +
          p * (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x t)).rank := by
    intro c hs hd w hw u x t
    have htr := (h.outer_projectors hp ho hm hb_cop hs hd hw u x).2.2.2.2.2.2.1 t
    rw [heq_low u] at htr
    exact Nat.eq_of_mul_eq_mul_left hk_pos htr
  obtain ⟨c₀, hs₀, hd₀⟩ := splitter (prime_step hb_cop hm)
  have : NeZero ((p * m * (2 ^ a * R) : ℕ) : ℂ) := ⟨h.modulus⟩
  obtain ⟨w₀, hw₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (p * m * (2 ^ a * R))
  have hs_le_rowOdd : ∀ x : ZMod m,
      (∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t))) ≤
        ∑ u : ZMod p, (rowOdd p R A u).card := by
    intro x
    let s_x := ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t))
    have hps : p * s_x ≤ p * ∑ u : ZMod p, (rowOdd p R A u).card := by
      have hlhs : p * s_x = ∑ u : ZMod p, s_x := by simp [ZMod.card]
      rw [hlhs, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hsu : s_x = p * ((evalMat (w₀ ^ c₀) (polyQ (2 ^ a * R) A B u x)).rank +
          ∑ t : ZMod p, (evalMat (w₀ ^ c₀) (polyK (2 ^ a * R) A B u x t)).rank) := by
        dsimp [s_x]
        rw [Finset.sum_congr rfl fun t _ => hchild_formula hs₀ hd₀ hw₀ u x t,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul, ← Finset.mul_sum, mul_add]
      rw [hsu]
      exact Nat.mul_le_mul_left p
        (h.row_rank_bounds hp ho hm hR_odd hR_cop hk_odd hs₀ hd₀ hw₀ u x).1
    exact Nat.le_of_mul_le_mul_left hps hp.pos
  have hsum_s_eq : (∑ x : ZMod m, ∑ t : ZMod p,
      Fintype.card (Class (p * m) B (assemble x t))) = Fintype.card I := by
    rw [h.card]
    have h1 := sum_children (p := p) (m := m) B (fun _ => (1 : ℕ))
    simpa using h1.symm
  have heven : EvenHigh p m B := by
    by_contra hne_high
    have hnot_even : ∃ (x : ZMod m) (t₁ t₂ : ZMod p),
        Fintype.card (Class (p * m) B (assemble x t₂)) <
          Fintype.card (Class (p * m) B (assemble x t₁)) := by
      unfold EvenHigh at hne_high
      push Not at hne_high
      obtain ⟨x, t₁, t₂, hne⟩ := hne_high
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, t₂, t₁, hlt⟩
      · exact ⟨x, t₁, t₂, hgt⟩
    obtain ⟨x₁, t₁, t₂, hlt_c⟩ := hnot_even
    have hrow_quad : 4 * p * (∑ u : ZMod p, (rowOdd p R A u).card) ≤ (R + p) ^ 2 := by
      by_cases hsh_ne : (sharedRows p R A).Nonempty
      · obtain ⟨z_max, hz_max_mem, hz_max⟩ := exists_max_image (sharedRows p R A)
          (rowMult p R A) hsh_ne
        let ν := rowMult p R A z_max
        have hν2 : 2 ≤ ν := (mem_filter.mp hz_max_mem).2
        let S_zmax := (univ : Finset (ZMod p)).filter fun u => z_max ∈ rowOdd p R A u
        have hS_card : S_zmax.card = ν := rfl
        have hchoose : ∀ s : S_zmax, ∃ i : I,
            (A i : ZMod p) = s.val ∧ (A i : ZMod R) = z_max := by
          intro s
          have hs_mem : z_max ∈ rowOdd p R A s.val := (mem_filter.mp s.property).2
          obtain ⟨i, hi⟩ := exists_elem_of_mem_rowOdd hs_mem
          exact ⟨i.val, i.property, hi⟩
        choose iOf hi_dig hi_res_eq using hchoose
        have hi_res : ∀ s₁ s₂ : S_zmax, (R : ℤ) ∣ A (iOf s₁) - A (iOf s₂) := fun s₁ s₂ => by
          rw [same_iff, hi_res_eq s₁, hi_res_eq s₂]
        obtain ⟨r, hν_le_pow, hdvd_high⟩ := h.row_share_dvd_high_diff hp ho hm hR_odd hR_cop
          hne_high (fun s : S_zmax => s.val) Subtype.val_injective iOf hi_dig hi_res
        rw [Fintype.card_coe, hS_card] at hν_le_pow
        have hdvd_nat : 2 ^ r ∣
            Fintype.card (Class (p * m) B (assemble x₁ t₁)) -
              Fintype.card (Class (p * m) B (assemble x₁ t₂)) := by
          have hz_dvd := hdvd_high x₁ t₁ t₂
          rw [← Nat.cast_sub (le_of_lt hlt_c)] at hz_dvd
          exact Int.natCast_dvd_natCast.mp hz_dvd
        have hexcl_ge_ν : ∀ u : ZMod p, ν ≤ (exclRows p R A u).card := by
          intro u
          have hc₁ := hchild_formula hs₀ hd₀ hw₀ u x₁ t₁
          have hc₂ := hchild_formula hs₀ hd₀ hw₀ u x₁ t₂
          let g₁ := (evalMat (w₀ ^ c₀) (polyK (2 ^ a * R) A B u x₁ t₁)).rank
          let g₂ := (evalMat (w₀ ^ c₀) (polyK (2 ^ a * R) A B u x₁ t₂)).rank
          have hg_lt : g₂ < g₁ := by
            change Fintype.card (Class (p * m) B (assemble x₁ t₁)) = _ + p * g₁ at hc₁
            change Fintype.card (Class (p * m) B (assemble x₁ t₂)) = _ + p * g₂ at hc₂
            by_contra hnot
            have hle_p : p * g₁ ≤ p * g₂ := Nat.mul_le_mul_left p (by omega)
            omega
          have hsub_eq : Fintype.card (Class (p * m) B (assemble x₁ t₁)) -
              Fintype.card (Class (p * m) B (assemble x₁ t₂)) = p * (g₁ - g₂) := by
            change Fintype.card (Class (p * m) B (assemble x₁ t₁)) = _ + p * g₁ at hc₁
            change Fintype.card (Class (p * m) B (assemble x₁ t₂)) = _ + p * g₂ at hc₂
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [hsub_eq] at hdvd_nat
          have h2rp_cop : (2 ^ r).Coprime p := h2p.pow_left r
          have hdvd_g : 2 ^ r ∣ g₁ - g₂ := h2rp_cop.dvd_of_dvd_mul_left hdvd_nat
          have h2r_le_g : 2 ^ r ≤ g₁ - g₂ := Nat.le_of_dvd (by omega) hdvd_g
          have hg₁_le_sum : g₁ ≤
              ∑ t : ZMod p, (evalMat (w₀ ^ c₀) (polyK (2 ^ a * R) A B u x₁ t)).rank :=
            Finset.single_le_sum
              (f := fun t => (evalMat (w₀ ^ c₀) (polyK (2 ^ a * R) A B u x₁ t)).rank)
              (fun _ _ => Nat.zero_le _) (mem_univ t₁)
          have hsum_le_excl :=
            (h.row_rank_bounds hp ho hm hR_odd hR_cop hk_odd hs₀ hd₀ hw₀ u x₁).2
          omega
        let E_A := ∑ u : ZMod p, (exclRows p R A u).card
        have hEp : p * ν ≤ E_A := by
          calc
            p * ν = ∑ _u : ZMod p, ν := by simp [ZMod.card]
            _ ≤ E_A := Finset.sum_le_sum fun u _ => hexcl_ge_ν u
        have hrow_le : (∑ u : ZMod p, (rowOdd p R A u).card) ≤
            E_A + ν * (sharedRows p R A).card := by
          rw [sum_rowOdd_card_eq]
          apply Nat.add_le_add_left
          calc
            ∑ z ∈ sharedRows p R A, rowMult p R A z
              ≤ ∑ _z ∈ sharedRows p R A, ν := Finset.sum_le_sum fun z hz => hz_max z hz
            _ = ν * (sharedRows p R A).card := by simp [mul_comm]
        exact quad_count_bound hν2 (exclRows_and_shared_le_R (p := p) (R := R) (A := A))
          hrow_le hEp
      · rw [Finset.not_nonempty_iff_eq_empty] at hsh_ne
        have hrow_le_R : (∑ u : ZMod p, (rowOdd p R A u).card) ≤ R := by
          rw [sum_rowOdd_card_eq, hsh_ne, Finset.sum_empty, add_zero]
          have hle := exclRows_and_shared_le_R (p := p) (R := R) (A := A)
          rw [hsh_ne, card_empty, add_zero] at hle
          exact hle
        exact le_trans (Nat.mul_le_mul_left (4 * p) hrow_le_R) h4pR
    have htotal : 4 * p * Fintype.card I ≤ m * (R + p) ^ 2 := by
      rw [← hsum_s_eq, Finset.mul_sum]
      calc
        (∑ x : ZMod m, 4 * p * ∑ t : ZMod p, Fintype.card (Class (p * m) B (assemble x t)))
          ≤ ∑ _x : ZMod m, (R + p) ^ 2 := Finset.sum_le_sum fun x _ =>
              le_trans (Nat.mul_le_mul_left (4 * p) (hs_le_rowOdd x)) hrow_quad
        _ = m * (R + p) ^ 2 := by simp [ZMod.card]
    omega
  refine ⟨ha, heq_low, heven, ?_⟩
  intro c hs hd w hw u x t s
  have hg_zero : ∀ r : ZMod p,
      (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x r)).rank = 0 := by
    intro r
    by_contra hne0
    have hg_pos : 1 ≤ (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x r)).rank := by omega
    have hexcl_ge_p : ∀ s' : ZMod p, p ≤ (exclCols p m R B x s').card := by
      intro s'
      have hsum_v : p ≤
          ∑ v : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B v x s')).rank := by
        have hv_pos : ∀ v : ZMod p,
            1 ≤ (evalMat (w ^ c) (polyK (2 ^ a * R) A B v x s')).rank := by
          intro v
          have hc_s' := hchild_formula hs hd hw v x s'
          have hc_r := hchild_formula hs hd hw u x r
          have hd_eq := h.dRank_indep hp ho hm hb_cop hs hd hw x v u
          have hev := heven x s' r
          have hpeq : p * (evalMat (w ^ c) (polyK (2 ^ a * R) A B v x s')).rank =
              p * (evalMat (w ^ c) (polyK (2 ^ a * R) A B u x r)).rank := by omega
          have hgeq := Nat.eq_of_mul_eq_mul_left hp.pos hpeq
          omega
        calc
          p = ∑ _v : ZMod p, 1 := by simp [ZMod.card]
          _ ≤ ∑ v : ZMod p, (evalMat (w ^ c) (polyK (2 ^ a * R) A B v x s')).rank :=
              Finset.sum_le_sum fun v _ => hv_pos v
      exact le_trans hsum_v
        (h.exclCols_card_ge hp ho hm hR_odd hR_cop hk_odd hs hd hw x u s').2
    have hp2_le_R : p ^ 2 ≤ R := by
      calc
        p ^ 2 = p * p := sq p
        _ = ∑ _s' : ZMod p, p := by simp [ZMod.card]
        _ ≤ ∑ s' : ZMod p, (exclCols p m R B x s').card :=
            Finset.sum_le_sum fun s' _ => hexcl_ge_p s'
        _ ≤ (∑ s' : ZMod p, (exclCols p m R B x s').card) + (repCols p m R B x).card :=
            Nat.le_add_right _ _
        _ ≤ R := excl_and_rep_le_R (p := p) (m := m) (R := R) (B := B) x
    omega
  have hb_ne : 2 ^ a * R ≠ 0 := (Nat.pos_of_mul_pos_left h.pos).ne'
  have hζC : IsPrimitiveRoot (w ^ c) (2 ^ a * R) := isPrimitiveRoot_strip h.pos hs hd hw
  have hK_zero : ∀ r : ZMod p,
      (Fintype.card I : ℂ) • lowBlock (w ^ c) A B u (assemble x r) =
        (p : ℂ) • (lowBlock (w ^ c) A B u (assemble x 0) *
          lowBlock (w ^ c) A B u (assemble x 1)) := by
    intro r
    have hK0 := matrix_eq_zero_of_rank_zero _ (hg_zero r)
    dsimp [polyK] at hK0
    rw [evalMat_sub, evalMat_nsmul, evalMat_nsmul, evalMat_mul,
      evalMat_polyLowBlock_complex hb_ne hζC, evalMat_polyLowBlock_complex hb_ne hζC,
      evalMat_polyLowBlock_complex hb_ne hζC, sub_eq_zero] at hK0
    exact hK0
  have hkC : (Fintype.card I : ℂ) ≠ 0 := by rw [h.card]; exact h.size
  have heq_smul : (Fintype.card I : ℂ) • lowBlock (w ^ c) A B u (assemble x t) =
      (Fintype.card I : ℂ) • lowBlock (w ^ c) A B u (assemble x s) :=
    (hK_zero t).trans (hK_zero s).symm
  ext i j
  have hij := congrArg (fun M => M i j) heq_smul
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hkC hij

end EqualLowQuadraticLock

end TruthMines.OddFuglede
