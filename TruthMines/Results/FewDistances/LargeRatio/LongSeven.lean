module

public import TruthMines.Results.FewDistances.LargeRatio.NearCubeNorm

@[expose] public section

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWLongSeven
open SWNearCubeNorm
theorem six_corner_locks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (I : Fin 6 → Type*) (P : ∀ k, I k → Point3) (inh : ∀ k, Nonempty (I k))
    {r lam : ℝ} (hr : r < 1/2) (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1)
    (box : ∀ k i, let p := P k i; (0≤p.1 ∧ p.1≤1) ∧ (0≤p.2.1 ∧ p.2.1≤1) ∧ (0≤p.2.2 ∧ p.2.2≤1))
    (near : ∀ k i, let p := P k i; let c := corner k;
      |p.1-c.1|≤r ∧ |p.2.1-c.2.1|≤r ∧ |p.2.2-c.2.2|≤r)
    (far : ∀ k l, k≠l → ∀ i j, ‖T (P k i - P l j)‖=1) :
    (∀ i : I 1, (P 1 i).1 = 0) ∧
    (∀ i : I 1, (P 1 i).2.2 = 1) ∧
    (∀ i : I 2, (P 2 i).2.1 = 0) ∧
    (∀ i : I 2, (P 2 i).2.2 = 0) ∧
    (∀ i : I 3, (P 3 i).2.1 = 0) ∧
    (∀ i : I 3, (P 3 i).2.2 = 1) ∧
    (∀ i : I 4, (P 4 i).1 = 1) ∧
    (∀ i : I 4, (P 4 i).2.1 = 1) ∧
    (∀ i : I 4, (P 4 i).2.2 = 0) ∧
    (∀ i : I 5, (P 5 i).1 = 1) ∧
    (∀ i : I 5, (P 5 i).2.1 = 1) ∧
    (∀ i : I 5, (P 5 i).2.2 = 1) ∧
    (∀ i : I 0, (P 0 i).2.2 = 0) ∧
    (∀ i : I 0, (P 0 i).1 = 0) := by
  obtain ⟨PX,PY,PZ⟩ := seven_norm_axes T hlam hD
  have e01 (i : I 0) (j : I 1) : (P 0 i).2.2 = 0 ∧ (P 1 j).2.2 = 1 := by
    have hi := near 0 i
    have hj := near 1 j
    have bi := box 0 i
    have bj := box 1 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 1 0 (by decide) j i
    exact unit_prism_locks_edge T PZ hr
      (u₀ := 0) (p₀ := 1) (by norm_num) (by norm_num)
      bi2 bj2 bi0 bj0 bi1 bj1 i2 j2 i0 j0 i1 j1 hd
  have e04 (i : I 0) (j : I 4) : (P 0 i).1 = 0 ∧ (P 4 j).1 = 1 := by
    have hi := near 0 i
    have hj := near 4 j
    have bi := box 0 i
    have bj := box 4 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 4 0 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotX) PX hr
      (u₀ := 1) (p₀ := 0) (by norm_num) (by norm_num)
      bi0 bj0 bi1 bj1 bi2 bj2 i0 j0 i1 j1 i2 j2 hd
  have e15 (i : I 1) (j : I 5) : (P 1 i).1 = 0 ∧ (P 5 j).1 = 1 := by
    have hi := near 1 i
    have hj := near 5 j
    have bi := box 1 i
    have bj := box 5 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 5 1 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotX) PX hr
      (u₀ := 1) (p₀ := 1) (by norm_num) (by norm_num)
      bi0 bj0 bi1 bj1 bi2 bj2 i0 j0 i1 j1 i2 j2 hd
  have e23 (i : I 2) (j : I 3) : (P 2 i).2.2 = 0 ∧ (P 3 j).2.2 = 1 := by
    have hi := near 2 i
    have hj := near 3 j
    have bi := box 2 i
    have bj := box 3 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 3 2 (by decide) j i
    exact unit_prism_locks_edge T PZ hr
      (u₀ := 1) (p₀ := 0) (by norm_num) (by norm_num)
      bi2 bj2 bi0 bj0 bi1 bj1 i2 j2 i0 j0 i1 j1 hd
  have e24 (i : I 2) (j : I 4) : (P 2 i).2.1 = 0 ∧ (P 4 j).2.1 = 1 := by
    have hi := near 2 i
    have hj := near 4 j
    have bi := box 2 i
    have bj := box 4 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 4 2 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotY) PY hr
      (u₀ := 0) (p₀ := 1) (by norm_num) (by norm_num)
      bi1 bj1 bi2 bj2 bi0 bj0 i1 j1 i2 j2 i0 j0 hd
  have e35 (i : I 3) (j : I 5) : (P 3 i).2.1 = 0 ∧ (P 5 j).2.1 = 1 := by
    have hi := near 3 i
    have hj := near 5 j
    have bi := box 3 i
    have bj := box 5 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 5 3 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotY) PY hr
      (u₀ := 1) (p₀ := 1) (by norm_num) (by norm_num)
      bi1 bj1 bi2 bj2 bi0 bj0 i1 j1 i2 j2 i0 j0 hd
  have e45 (i : I 4) (j : I 5) : (P 4 i).2.2 = 0 ∧ (P 5 j).2.2 = 1 := by
    have hi := near 4 i
    have hj := near 5 j
    have bi := box 4 i
    have bj := box 5 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 5 4 (by decide) j i
    exact unit_prism_locks_edge T PZ hr
      (u₀ := 1) (p₀ := 1) (by norm_num) (by norm_num)
      bi2 bj2 bi0 bj0 bi1 bj1 i2 j2 i0 j0 i1 j1 hd
  have H10 (i : I 1) : (P 1 i).1 = 0 :=
    (e15 i (Classical.choice (inh 5))).1
  have H12 (i : I 1) : (P 1 i).2.2 = 1 :=
    (e01 (Classical.choice (inh 0)) i).2
  have H21 (i : I 2) : (P 2 i).2.1 = 0 :=
    (e24 i (Classical.choice (inh 4))).1
  have H22 (i : I 2) : (P 2 i).2.2 = 0 :=
    (e23 i (Classical.choice (inh 3))).1
  have H31 (i : I 3) : (P 3 i).2.1 = 0 :=
    (e35 i (Classical.choice (inh 5))).1
  have H32 (i : I 3) : (P 3 i).2.2 = 1 :=
    (e23 (Classical.choice (inh 2)) i).2
  have H40 (i : I 4) : (P 4 i).1 = 1 :=
    (e04 (Classical.choice (inh 0)) i).2
  have H41 (i : I 4) : (P 4 i).2.1 = 1 :=
    (e24 (Classical.choice (inh 2)) i).2
  have H42 (i : I 4) : (P 4 i).2.2 = 0 :=
    (e45 i (Classical.choice (inh 5))).1
  have H50 (i : I 5) : (P 5 i).1 = 1 :=
    (e15 (Classical.choice (inh 1)) i).2
  have H51 (i : I 5) : (P 5 i).2.1 = 1 :=
    (e35 (Classical.choice (inh 3)) i).2
  have H52 (i : I 5) : (P 5 i).2.2 = 1 :=
    (e45 (Classical.choice (inh 4)) i).2
  have H02 (i : I 0) : (P 0 i).2.2 = 0 :=
    (e01 i (Classical.choice (inh 1))).1
  have H00 (i : I 0) : (P 0 i).1 = 0 :=
    (e04 i (Classical.choice (inh 4))).1
  exact ⟨H10,H12,H21,H22,H31,H32,H40,H41,H42,H50,H51,H52,H02,H00⟩
theorem no_three_equal_line_distances {x y z r : ℝ} (hr : 0<r)
    (hxy : |x-y|=r) (hxz : |x-z|=r) (hyz : |y-z|=r) : False := by
  by_cases h₁ : 0≤x-y <;> by_cases h₂ : 0≤x-z <;> by_cases h₃ : 0≤y-z
  all_goals first | rw [abs_of_nonneg h₁] at hxy | rw [abs_of_nonpos (le_of_not_ge h₁)] at hxy
  all_goals first | rw [abs_of_nonneg h₂] at hxz | rw [abs_of_nonpos (le_of_not_ge h₂)] at hxz
  all_goals first | rw [abs_of_nonneg h₃] at hyz | rw [abs_of_nonpos (le_of_not_ge h₃)] at hyz
  all_goals linarith

theorem equilateral_line_card {ι : Type*} [Fintype ι] (t : ι → ℝ) {r : ℝ} (hr : 0<r)
    (h : ∀ i j, i≠j → |t i-t j|=r) : Fintype.card ι ≤ 2 := by
  classical
  by_cases H : Nonempty ι
  · obtain ⟨a⟩ := H
    let f : ι → Bool := fun i => decide (i=a)
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hn
      by_cases hi : i=a
      · subst i
        simpa [f,Ne.symm hn] using hij
      by_cases hj : j=a
      · subst j
        simpa [f,hn] using hij
      exact no_three_equal_line_distances hr (h i j hn) (h i a hi) (h j a hj)
    simpa using Fintype.card_le_of_injective f hf
  · haveI : IsEmpty ι := not_nonempty_iff.mp H
    simp

theorem normed_equilateral_affine_line_card {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p u : E) (t : ι → ℝ) {r : ℝ} (hr : 0<r)
    (h : ∀ i j, i≠j → ‖(p+t i • u)-(p+t j • u)‖=r) : Fintype.card ι ≤ 2 := by
  apply equilateral_line_card (fun i => t i * ‖u‖) hr
  intro i j hn
  have hij := h i j hn
  have hh : (p+t i • u)-(p+t j • u)=(t i-t j) • u := by
    rw [sub_smul,add_sub_add_left_eq_sub]
  rw [hh,norm_smul,Real.norm_eq_abs] at hij
  rw [←sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact hij
theorem seven_normalized_long_classes_le_seventeen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (I : Fin 6 → Type*) [∀ k, Fintype (I k)]
    (P : ∀ k, I k → Point3) (inh : ∀ k, Nonempty (I k))
    {r lam : ℝ} (hr : 0<r ∧ r < 1/2) (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1)
    (box : ∀ k i, let p := P k i; (0≤p.1 ∧ p.1≤1) ∧ (0≤p.2.1 ∧ p.2.1≤1) ∧ (0≤p.2.2 ∧ p.2.2≤1))
    (near : ∀ k i, let p := P k i; let c := corner k;
      |p.1-c.1|≤r ∧ |p.2.1-c.2.1|≤r ∧ |p.2.2-c.2.2|≤r)
    (far : ∀ k l, k≠l → ∀ i j, ‖T (P k i - P l j)‖=1)
    (short : ∀ k i j, i≠j → ‖T (P k i - P k j)‖=r)
    (exceptional : ℕ) (he : exceptional≤7) :
    exceptional + Fintype.card (I 0) + Fintype.card (I 1) +
      Fintype.card (I 2) + Fintype.card (I 3) + Fintype.card (I 4) +
      Fintype.card (I 5) ≤ 17 := by
  obtain ⟨H10,H12,H21,H22,H31,H32,H40,H41,H42,H50,H51,H52,H02,H00⟩ := six_corner_locks T I P inh hr.2 hlam hD box near far
  have c0 : Fintype.card (I 0) ≤ 2 := by
    have e (i : I 0) : P 0 i = ((0,0,0) : Point3) + (P 0 i).2.1 • ((0,1,0) : Point3) := by
      rw [show P 0 i = ((0,(P 0 i).2.1,0) : Point3) from by
        conv_lhs => rw [show P 0 i = ((P 0 i).1,(P 0 i).2.1,(P 0 i).2.2) from rfl]
        rw [H00 i,H02 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,0)) (T (0,1,0))
      (fun i : I 0 => (P 0 i).2.1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 0 i j hn
  have c1 : Fintype.card (I 1) ≤ 2 := by
    have e (i : I 1) : P 1 i = ((0,0,1) : Point3) + (P 1 i).2.1 • ((0,1,0) : Point3) := by
      rw [show P 1 i = ((0,(P 1 i).2.1,1) : Point3) from by
        conv_lhs => rw [show P 1 i = ((P 1 i).1,(P 1 i).2.1,(P 1 i).2.2) from rfl]
        rw [H10 i,H12 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,1)) (T (0,1,0))
      (fun i : I 1 => (P 1 i).2.1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 1 i j hn
  have c2 : Fintype.card (I 2) ≤ 2 := by
    have e (i : I 2) : P 2 i = ((0,0,0) : Point3) + (P 2 i).1 • ((1,0,0) : Point3) := by
      rw [show P 2 i = (((P 2 i).1,0,0) : Point3) from by
        conv_lhs => rw [show P 2 i = ((P 2 i).1,(P 2 i).2.1,(P 2 i).2.2) from rfl]
        rw [H21 i,H22 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,0)) (T (1,0,0))
      (fun i : I 2 => (P 2 i).1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 2 i j hn
  have c3 : Fintype.card (I 3) ≤ 2 := by
    have e (i : I 3) : P 3 i = ((0,0,1) : Point3) + (P 3 i).1 • ((1,0,0) : Point3) := by
      rw [show P 3 i = (((P 3 i).1,0,1) : Point3) from by
        conv_lhs => rw [show P 3 i = ((P 3 i).1,(P 3 i).2.1,(P 3 i).2.2) from rfl]
        rw [H31 i,H32 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,1)) (T (1,0,0))
      (fun i : I 3 => (P 3 i).1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 3 i j hn
  have c4 : Fintype.card (I 4) ≤ 1 := by
    have e (i : I 4) : P 4 i = ((1,1,0) : Point3) := by
      rw [show P 4 i = ((P 4 i).1,(P 4 i).2.1,(P 4 i).2.2) from rfl]
      rw [H40 i,H41 i,H42 i]
    have hs : Subsingleton (I 4) := ⟨fun i j => by
      by_contra hn
      have hh := short 4 i j hn
      rw [e i,e j,sub_self,map_zero,norm_zero] at hh
      exact hr.1.ne hh⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr hs
  have c5 : Fintype.card (I 5) ≤ 1 := by
    have e (i : I 5) : P 5 i = ((1,1,1) : Point3) := by
      rw [show P 5 i = ((P 5 i).1,(P 5 i).2.1,(P 5 i).2.2) from rfl]
      rw [H50 i,H51 i,H52 i]
    have hs : Subsingleton (I 5) := ⟨fun i j => by
      by_contra hn
      have hh := short 5 i j hn
      rw [e i,e j,sub_self,map_zero,norm_zero] at hh
      exact hr.1.ne hh⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr hs
  omega
theorem seven_long_with_representatives_le_seventeen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (I : Fin 6 → Type*) [∀ k, Fintype (I k)]
    (P : ∀ k, I k → Point3) (rep : ∀ k, I k)
    (rep_corner : ∀ k, P k (rep k) = corner k)
    {r lam : ℝ} (hr : 0<r ∧ r < 1/2) (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1)
    (outer : ∀ p : Point3, |p.1|≤‖T p‖ ∧ |p.2.1|≤‖T p‖ ∧ |p.2.2|≤‖T p‖)
    (far : ∀ k l, k≠l → ∀ i j, ‖T (P k i - P l j)‖=1)
    (short : ∀ k i j, i≠j → ‖T (P k i - P k j)‖=r)
    (exceptional : ℕ) (he : exceptional≤7) :
    exceptional + Fintype.card (I 0) + Fintype.card (I 1) +
      Fintype.card (I 2) + Fintype.card (I 3) + Fintype.card (I 4) +
      Fintype.card (I 5) ≤ 17 := by
  classical
  have close (k : Fin 6) (i : I k) : ‖T (P k i-corner k)‖≤r := by
    rw [←rep_corner k]
    by_cases e : i=rep k
    · subst i
      simpa using hr.1.le
    · exact (short k i (rep k) e).le
  have box (k : Fin 6) (i : I k) := coordinate_box_of_corner_diameter T outer (P k i) (by
    intro l
    by_cases e : k=l
    · subst l; exact (close k i).trans (by linarith [hr.2])
    · rw [←rep_corner l,far k l e i (rep l)])
  have near (k : Fin 6) (i : I k) :
      |(P k i).1-(corner k).1|≤r ∧ |(P k i).2.1-(corner k).2.1|≤r ∧
       |(P k i).2.2-(corner k).2.2|≤r := by
    have A := outer (P k i-corner k)
    exact ⟨A.1.trans (close k i),A.2.1.trans (close k i),A.2.2.trans (close k i)⟩
  exact seven_normalized_long_classes_le_seventeen T I P (fun k => ⟨rep k⟩)
    hr hlam hD box near far short exceptional he
theorem seven_actual_classes_from_near_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (Ti : Function.Injective T) (Ts : Function.Surjective T)
    (o : E) (I : Fin 7 → Type*) [∀ i,Fintype (I i)]
    (X : ∀ i,I i → E) (rep : ∀ i,I i)
    (R : Fin 7 → E) (At : ∀ i,R i=X i (rep i))
    (r t : ℝ) (rH : 0<r ∧ r<1/2) (ht : 0≤t ∧ t≤1)
    (shape : Set.range R=(fun a : Point3=>o+T a) '' sevenCorners t)
    (short : ∀ i p q,p≠q → ‖X i p-X i q‖=r)
    (long : ∀ i j,i≠j → ∀ p q,‖X i p-X j q‖=1)
    (cap : ∀ i,Fintype.card (I i)≤8) :
    ∑ i,Fintype.card (I i)≤18 := by
  classical
  let D := (Fin.cases (0,0,t) corner : Fin 7 → Point3)
  have ⟨Di,Dr⟩ := seven_corner_indexing t
  have matched (i : Fin 7) : ∃ j,R j=o+T (D i) := by
    have M : o+T (D i)∈Set.range R := by
      rw [shape]
      exact ⟨D i,Dr ▸ Set.mem_range_self i,rfl⟩
    exact M
  choose b bE using matched
  have bi : Function.Injective b := by
    intro i j eq
    apply Di
    apply Ti
    exact add_left_cancel ((bE i).symm.trans ((congrArg R eq).trans (bE j)))
  let σ := Equiv.ofBijective b ⟨bi,Finite.injective_iff_surjective.mp bi⟩
  have coords (i : Fin 7) (p : I i) : ∃ a : Point3,T a=X i p-o := Ts _
  choose A AE using coords
  let J (i : Fin 6) := I (σ i.succ)
  let P (i : Fin 6) (p : J i) := A (σ i.succ) p
  have Acoord (i : Fin 7) (p : I i) : o+T (A i p)=X i p := by rw [AE]; abel
  have Pr (i : Fin 6) : P i (rep (σ i.succ))=corner i := by
    apply Ti
    dsimp [P]
    rw [AE,←At]
    have H := bE i.succ
    change R (σ i.succ)=o+T (corner i) at H
    rw [H]
    abel
  have eq (i j) (p : I i) (q : I j) :
      T (A i p-A j q)=X i p-X j q := by
    rw [map_sub,AE,AE]
    abel
  have unit (p : Point3) (hp : p∈sevenCorners t) (q : Point3) (hq : q∈sevenCorners t) (ne : p≠q) :
      ‖T (p-q)‖=1 := by
    have pP : p∈Set.range D := Dr.symm ▸ hp
    have qP : q∈Set.range D := Dr.symm ▸ hq
    obtain ⟨i,rfl⟩ := pP
    obtain ⟨j,rfl⟩ := qP
    have neq : σ i≠σ j := σ.injective.ne (fun e=>ne (congrArg D e))
    have H := long _ _ neq (rep (σ i)) (rep (σ j))
    have Rb (k : Fin 7) : R (σ k)=o+T (D k) := bE k
    rw [←At,←At,Rb,Rb] at H
    rw [map_sub]
    convert H using 2 <;> abel
  have distD (p) (hp : p∈sevenCorners t) (q) (hq : q∈sevenCorners t) : ‖T (p-q)‖≤1 := by
    by_cases he : p=q
    · simp [he]
    · exact (unit _ hp _ hq he).le
  have outer := (seven_near_cube_axes_and_box T ht unit).2.2.2.1
  have out := seven_long_with_representatives_le_seventeen T J P
    (fun i=>rep (σ i.succ)) Pr rH ht distD outer
    (fun i j ne p q=>by
      change ‖T (A (σ i.succ) p-A (σ j.succ) q)‖=1
      rw [eq]
      exact long _ _ (σ.injective.ne ((Fin.succ_injective _).ne ne)) _ _)
    (fun i p q ne=>by
      change ‖T (A (σ i.succ) p-A (σ i.succ) q)‖=r
      rw [eq]
      exact short _ _ _ ne)
    7 (by decide)
  have c0 := cap (σ 0)
  have TOT := Equiv.sum_comp σ (fun i=>Fintype.card (I i))
  rw [←TOT,Fin.sum_univ_succ,Fin.sum_univ_six]
  change Fintype.card (I (σ 0))+
      (Fintype.card (J 0)+Fintype.card (J 1)+Fintype.card (J 2)+Fintype.card (J 3)+
        Fintype.card (J 4)+Fintype.card (J 5))≤18
  omega

end SWLongSeven
end TruthMines.FewDistances.LargeRatio
