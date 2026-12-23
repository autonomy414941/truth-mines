module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.RootMatrices
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.BruhatRanks

/-!
# Bruhat cells in the actual quotient flag
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Filter Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open RankCounts RankScore


namespace DoubleCells

variable {F : Type*} [Field F] {n : ℕ}

def doubleBorelCell (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) : Set (Gn n F) :=
  {g | ∃ b c : upperBorel (F := F) n, g = b.val * Gn.perm F w * c.val}

private theorem mem_borel_of_mem_unipotent (g : Gn n F) (hg : g ∈ Gn.N n F) :
    g ∈ upperBorel (F := F) n := by
  constructor
  · intro i j hij
    have h := (Gn.mem_N g).mp hg hij.le
    change (g.val : Matrix (Fin n) (Fin n) F) i j = 0
    simpa only [id_eq,Matrix.one_apply_ne hij.ne'] using h
  · intro i j hij
    have h := (Gn.mem_N g⁻¹).mp ((Gn.N n F).inv_mem hg) hij.le
    change (g⁻¹).val i j = 0
    simpa only [id_eq,Matrix.one_apply_ne hij.ne'] using h

set_option maxHeartbeats 500000 in
theorem exists_doubleBorelCell (g : Gn n F) : ∃ w, g ∈ doubleBorelCell F w := by
  change ∃ (w : Equiv.Perm (Fin n)) (b c : upperBorel (F := F) n), g = b.val * Gn.perm F w * c.val
  obtain ⟨x,hx,y,hy,a,w,h⟩ := Gn.bruhat g
  let b₁ : upperBorel (F := F) n := ⟨x,mem_borel_of_mem_unipotent x hx⟩ * diagonalInBorel a
  let b₂ : upperBorel (F := F) n := ⟨y,mem_borel_of_mem_unipotent y hy⟩
  refine Exists.intro w (Exists.intro b₁ (Exists.intro b₂ ?_))
  have hb₁ : b₁.val = x * Gn.diag a := rfl
  have hb₂ : b₂.val = y := rfl
  rw [hb₁,hb₂]
  exact h

theorem mem_doubleBorelCell_iff_rank (g : Gn n F) (w : Equiv.Perm (Fin n)) :
    g ∈ doubleBorelCell F w ↔
      ∀ a : Fin (n+1) × Fin (n+1), rankProfile g a.1.val a.2.val = southwestPermCount w a.1.val a.2.val := by
  constructor
  · rintro ⟨b,c,rfl⟩ a
    exact rankProfile_doubleBorel b c w _ _
  · intro h
    obtain ⟨u,hu⟩ := exists_doubleBorelCell g
    have he : u = w := by
      apply southwestPermCount_injective_bounded
      intro i hi j hj
      let a : Fin (n+1) × Fin (n+1) := (⟨i,by omega⟩,⟨j,by omega⟩)
      have hu' := (show ∀ z : Fin (n+1) × Fin (n+1), rankProfile g z.1.val z.2.val =
        southwestPermCount u z.1.val z.2.val from by
          obtain ⟨b,c,hr⟩ := hu
          subst g
          exact fun z => rankProfile_doubleBorel b c u _ _) a
      exact hu'.symm.trans (h a)
    simpa only [he] using hu

/-- Right factors can be chosen in the same actual upper unipotent group. -/
theorem mem_doubleBorelCell_iff_rightUnipotent (g : Gn n F) (w : Equiv.Perm (Fin n)) :
    g ∈ doubleBorelCell F w ↔
    ∃ (b : upperBorel (F := F) n) (u : Gn.N n F), g = b.val * Gn.perm F w * u.val := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,a,z,hz⟩ := Gn.bruhat g
    let b : upperBorel (F := F) n := ⟨x,mem_borel_of_mem_unipotent x hx⟩ * diagonalInBorel a
    let u : Gn.N n F := ⟨y,hy⟩
    have hbu : g = b.val * Gn.perm F z * u.val := hz
    have hg : g ∈ doubleBorelCell F z := ⟨b,⟨y,mem_borel_of_mem_unipotent y hy⟩,hbu⟩
    have hz' : z = w := by
      apply southwestPermCount_injective_bounded
      intro i hi j hj
      let c : Fin (n+1) × Fin (n+1) := (⟨i,by omega⟩,⟨j,by omega⟩)
      exact ((mem_doubleBorelCell_iff_rank g z).mp hg c).symm.trans
        ((mem_doubleBorelCell_iff_rank g w).mp h c)
    exact ⟨b,u,hz' ▸ hbu⟩
  · rintro ⟨b,u,h⟩
    exact ⟨b,⟨u,mem_borel_of_mem_unipotent (F := F) (n := n) u.val u.prop⟩,h⟩

theorem rightUnipotent_mul_mem_doubleBorelCell (g : Gn n F)
    (w : Equiv.Perm (Fin n)) (u : Gn.N n F) (hg : g ∈ doubleBorelCell F w) :
    g * u.val ∈ doubleBorelCell F w := by
  obtain ⟨b,c,rfl⟩ := (mem_doubleBorelCell_iff_rightUnipotent g w).mp hg
  exact (mem_doubleBorelCell_iff_rightUnipotent _ _).mpr ⟨b,c*u,by simp [mul_assoc]⟩

def reverseScore (n : ℕ) : ℕ :=
  ∑ z : Fin (n+1) × Fin (n+1), southwestPermCount (Fin.revPerm (n := n)) z.1.val z.2.val

theorem rankScore_le_reverseScore (g : Gn n F) : rankScore g ≤ reverseScore n := by
  obtain ⟨u,hu⟩ := exists_doubleBorelCell g
  have hie := (mem_doubleBorelCell_iff_rank g u).mp hu
  unfold rankScore reverseScore
  apply Finset.sum_le_sum
  intro z _
  rw [hie z]
  exact southwestPermCount_le_reverse u _ _

theorem rankScore_eq_reverseScore_iff (g : Gn n F) :
    rankScore g = reverseScore n ↔ g ∈ doubleBorelCell F (Fin.revPerm (n := n)) := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := exists_doubleBorelCell g
    have hie := (mem_doubleBorelCell_iff_rank g u).mp hu
    have hs : (∑ z : Fin (n+1) × Fin (n+1), southwestPermCount u z.1.val z.2.val) = reverseScore n := by
      simpa only [rankScore,hie] using h
    have he : u = Fin.revPerm := by
      apply southwestPermCount_injective_bounded
      intro i hi j hj
      apply le_antisymm (southwestPermCount_le_reverse u i j)
      by_contra hn
      let a : Fin (n+1) × Fin (n+1) := (⟨i,by omega⟩,⟨j,by omega⟩)
      have hlt : (∑ z : Fin (n+1) × Fin (n+1), southwestPermCount u z.1.val z.2.val) <
          reverseScore n := by
        unfold reverseScore
        apply Finset.sum_lt_sum (fun (z : Fin (n+1) × Fin (n+1)) _ => southwestPermCount_le_reverse u z.1.val z.2.val)
        exact ⟨a,Finset.mem_univ _,lt_of_not_ge hn⟩
      exact (ne_of_lt hlt) hs
    simpa only [he] using hu
  · intro h
    unfold rankScore reverseScore
    simp only [(mem_doubleBorelCell_iff_rank g _).mp h]

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

/-- The genuine long Weyl cell is open, obtained from the simultaneous
maximality of its actual southwest rank profile. -/
theorem longest_doubleBorelCell_isOpen : IsOpen (doubleBorelCell F (Fin.revPerm (n := n))) := by
  by_cases h : reverseScore n = 0
  · have he : doubleBorelCell F (Fin.revPerm (n := n)) = Set.univ := by
      refine Set.eq_univ_of_forall (fun g => (rankScore_eq_reverseScore_iff g).mp ?_)
      exact le_antisymm (rankScore_le_reverseScore g) (h.symm ▸ Nat.zero_le _)
    rw [he]
    exact isOpen_univ
  · have he : doubleBorelCell F (Fin.revPerm (n := n)) =
        ({g : Gn n F | rankScore g ≤ reverseScore n-1} : Set (Gn n F))ᶜ := by
      ext g
      change g ∈ doubleBorelCell F Fin.revPerm ↔ ¬rankScore g ≤ reverseScore n-1
      rw [← rankScore_eq_reverseScore_iff]
      have hle := rankScore_le_reverseScore g
      omega
    rw [he]
    exact (rankScore_closed_sublevel (reverseScore n-1)).isOpen_compl

end DoubleCells

end

section

open Matrix Filter Topology Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open RankCounts RankScore DoubleCells RankInvariance


namespace FlagGeometry

variable {F : Type*} [Field F] {n : ℕ}
local notation "G" => Gn n F
local notation "B" => upperBorel (F := F) n
abbrev Flag (n : ℕ) (F : Type*) [Field F] := Gn n F ⧸ upperBorel (F := F) n
local notation "X" => Flag n F

/-- The left flag quotient realized as the existing right-coset quotient
after inversion. -/
def leftFlag (g : G) : X := QuotientGroup.mk g⁻¹

theorem leftFlag_surjective : Function.Surjective (leftFlag (F := F) (n := n)) := by
  intro q
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨a⁻¹,by simp [leftFlag]⟩

theorem leftFlag_eq {g h : G} : leftFlag g = leftFlag h ↔ g * h⁻¹ ∈ B := by
  simpa only [leftFlag,inv_inv] using
    (QuotientGroup.eq (s := B) (a := g⁻¹) (b := h⁻¹))

@[simp] theorem leftFlag_borel_mul (b : B) (g : G) : leftFlag (b.val * g) = leftFlag g := by
  rw [leftFlag_eq]
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using b.prop

private theorem rankProfile_eq_of_leftFlag_eq {g h : G}
    (heq : leftFlag g = leftFlag h) (i j : ℕ) :
    rankProfile g i j = rankProfile h i j := by
  let b : B := ⟨g * h⁻¹,leftFlag_eq.mp heq⟩
  have hbh : b.val * h = g := by simp [b,mul_assoc]
  rw [← hbh]
  exact southwest_rank_borel_left b h i j

def flagRank (q : X) (i j : ℕ) : ℕ := rankProfile q.out⁻¹ i j

@[simp] theorem flagRank_leftFlag (g : G) (i j : ℕ) :
    flagRank (leftFlag g) i j = rankProfile g i j :=
  rankProfile_eq_of_leftFlag_eq
    (by simpa only [leftFlag,inv_inv] using (QuotientGroup.out_eq' (leftFlag g))) i j

def flagScore (q : X) : ℕ :=
  ∑ a : Fin (n+1) × Fin (n+1), flagRank q a.1.val a.2.val

@[simp] theorem flagScore_leftFlag (g : G) :
    flagScore (leftFlag g) = rankScore g := by simp [flagScore,rankScore]

def flagCell (w : Equiv.Perm (Fin n)) : Set X :=
  {q | ∀ a : Fin (n+1) × Fin (n+1),
    flagRank q a.1.val a.2.val = southwestPermCount w a.1.val a.2.val}

theorem leftFlag_mem_flagCell (g : G) (w : Equiv.Perm (Fin n)) :
    leftFlag g ∈ flagCell (F := F) w ↔ g ∈ doubleBorelCell F w := by
  simpa [flagCell] using (mem_doubleBorelCell_iff_rank g w).symm

theorem flagCell_cover (q : X) : ∃ w, q ∈ flagCell (F := F) w := by
  obtain ⟨g,rfl⟩ := leftFlag_surjective q
  obtain ⟨w,hw⟩ := exists_doubleBorelCell g
  exact ⟨w,(leftFlag_mem_flagCell g w).mpr hw⟩

theorem flagScore_le_reverseScore (q : X) : flagScore q ≤ reverseScore n := by
  obtain ⟨g,rfl⟩ := leftFlag_surjective q
  exact flagScore_leftFlag g ▸ rankScore_le_reverseScore g

theorem flagScore_eq_reverseScore_iff (q : X) :
    flagScore q = reverseScore n ↔ q ∈ flagCell (F := F) Fin.revPerm := by
  obtain ⟨g,rfl⟩ := leftFlag_surjective q
  rw [flagScore_leftFlag,leftFlag_mem_flagCell,rankScore_eq_reverseScore_iff]

theorem flagCell_eq_image (w : Equiv.Perm (Fin n)) :
    flagCell (F := F) w = Set.range (fun u : Gn.N n F => leftFlag (Gn.perm F w * u.val)) := by
  ext q
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := leftFlag_surjective q
    obtain ⟨b,u,rfl⟩ :=
      (mem_doubleBorelCell_iff_rightUnipotent g w).mp ((leftFlag_mem_flagCell g w).mp h)
    exact ⟨u,by rw [mul_assoc,leftFlag_borel_mul]⟩
  · rintro ⟨u,rfl⟩
    exact (leftFlag_mem_flagCell _ _).mpr
      ((mem_doubleBorelCell_iff_rightUnipotent _ _).mpr ⟨1,u,by simp⟩)

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

instance upperBorel_isClosed : IsClosed (B : Set G) := by
  let S := {g : G | ∀ i j : Fin n, j < i → g.val i j = 0}
  have hS : IsClosed S := by
    have he : S = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : j < i), {g : G | g.val i j = 0} := by
      ext g; simp [S]
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    have hval : Continuous (fun g : G => (g.val : Matrix (Fin n) (Fin n) F)) :=
      Units.continuous_val
    have hi : Continuous (fun M : Matrix (Fin n) (Fin n) F => M i) := continuous_apply i
    exact isClosed_eq ((continuous_apply j).comp (hi.comp hval)) continuous_const
  exact hS.inter (hS.preimage continuous_inv)

omit [T1Space F] in
theorem leftFlag_isOpenQuotientMap : IsOpenQuotientMap (leftFlag (F := F) (n := n)) := by
  exact (QuotientGroup.isOpenQuotientMap_mk (N := B)).comp (Homeomorph.inv G).isOpenQuotientMap

theorem flagRank_open_superlevel (i j r : ℕ) : IsOpen {q : X | r ≤ flagRank q i j} := by
  apply leftFlag_isOpenQuotientMap.isQuotientMap.isCoinducing.isOpen_preimage.mp
  simpa [Set.preimage] using (rankProfile_open_superlevel (F := F) (n := n) i j r)

theorem flagCell_locallyClosed (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed (flagCell (F := F) w) := by
  let P := Fin (n+1) × Fin (n+1)
  let a (p : P) := southwestPermCount w p.1.val p.2.val
  let O : Set X := ⋂ p : P, {q | a p ≤ flagRank q p.1.val p.2.val}
  let C : Set X := ⋂ p : P, {q | flagRank q p.1.val p.2.val ≤ a p}
  have ho : IsOpen O := isOpen_iInter_of_finite (fun p => flagRank_open_superlevel _ _ _)
  have hc : IsClosed C := by
    apply isClosed_iInter
    intro p
    rw [← isOpen_compl_iff]
    have hx : ({q : X | flagRank q p.1.val p.2.val ≤ a p} : Set X)ᶜ =
        {q : X | a p + 1 ≤ flagRank q p.1.val p.2.val} := by
      ext q; simp
    rw [hx]; exact flagRank_open_superlevel _ _ _
  refine ⟨O,C,ho,hc,?_⟩
  ext q
  simp only [Set.mem_inter_iff,C,O,Set.mem_iInter,Set.mem_ofPred_eq,flagCell]
  exact ⟨fun h => ⟨fun p => (h p).ge,fun p => (h p).le⟩,fun h p => le_antisymm (h.2 p) (h.1 p)⟩

end FlagGeometry

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
