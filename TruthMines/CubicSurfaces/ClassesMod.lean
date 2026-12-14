import TruthMines.CubicSurfaces.Modular
import TruthMines.CubicSurfaces.Vertical

/-! # Counting the regular portion at a single prime -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

structure Chart (F : Form) (B : ℕ) (x : Point) : Prop where
  small : Small B x
  last : x 3 ≠ 0
  zero : eval x F = 0
  regular : part F 2 x ≠ 0
  off : OffLines F x

def test (F H : Form) (i : Fin 2) (x : Point) :=
  x 3 * part F 2 x * part H (ax i) x

variable {F H : Form} {q B : ℕ} [Fact q.Prime] {i : Fin 2} {x : Point}

lemma mod_parts (hg : ¬ (q : ℤ) ∣ test F H i x) :
    (x 3 : ZMod q) ≠ 0 ∧ (part F 2 x : ZMod q) ≠ 0 ∧ (part H (ax i) x : ZMod q) ≠ 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,test,Int.cast_mul,Int.cast_mul] at hg
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hg),
    right_ne_zero_of_mul (left_ne_zero_of_mul hg),right_ne_zero_of_mul hg⟩

lemma class_card (h : F.IsHomogeneous 3) {n : ℕ} (g : H.IsHomogeneous n)
    (hz : pderiv 2 H = 0) (hq : 2*B < q) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F B x ∧ eval x H = 0 ∧ ¬ (q : ℤ) ∣ test F H i x)
    (hi : Set.InjOn proj s) {a : Vec (ZMod q)}
    (ha : ∀ x ∈ s, frame x (ZMod q) = a) : #s ≤ 3 := by
  apply collinear_card h (fun x hx =>
    ⟨(hs x hx).1.last,(hs x hx).1.zero,(hs x hx).1.off⟩)
  · intro x hx y hy e
    change frame x ℚ = frame y ℚ at e
    exact hi hx hy (by unfold proj; rw [e])
  intro x hx y hy z hze
  obtain ⟨cx,ex,dx⟩ := hs x hx
  obtain ⟨cy,ey,dy⟩ := hs y hy
  obtain ⟨cz,ez,dz⟩ := hs z hze
  obtain ⟨wx,fx,gx⟩ := mod_parts dx
  have wy := (mod_parts dy).1
  have wz := (mod_parts dz).1
  obtain ⟨v,hv⟩ := difference wx wy ((ha x hx).trans (ha y hy).symm)
  obtain ⟨u,hu⟩ := difference wx wz ((ha x hx).trans (ha z hze).symm)
  have hg : (part H 0 x : ZMod q) ≠ 0 ∨ (part H 1 x : ZMod q) ≠ 0 := by
    fin_cases i
    · exact Or.inl gx
    · exact Or.inr gx
  exact fun j k => minor_zero hq wx cx.small cy.small cz.small hv hu
    (wedge_mod h g ⟨cx.zero,ex⟩ ⟨cy.zero,ey⟩ ⟨cz.zero,ez⟩ wy wz fx hz hg hv hu j k)

lemma single_prime (h : F.IsHomogeneous 3) (hq : 2*B < q) {p : Curve}
    {v : Power → ℤ} {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F B x ∧ eval x (cone p.totalDegree p.support v) = 0 ∧
      ¬ (q : ℤ) ∣ test F (cone p.totalDegree p.support v) i x)
    (hi : Set.InjOn proj s) :
    #s ≤ 9 * p.totalDegree * q := by
  have hn := plane_mod (p := p) (q := q) (i := i) (v := v) (s := s)
    (fun x hx => ⟨(mod_parts (hs x hx).2.2).1,(hs x hx).2.1,(mod_parts (hs x hx).2.2).2.2⟩)
  have ht := projection_card (s := s) (R := ZMod q) h
    (fun x hx => ⟨(mod_parts (hs x hx).2.2).1,(hs x hx).1.zero,(mod_parts (hs x hx).2.2).2.1⟩)
  rw [show 9 * p.totalDegree * q = 3 * (3 * (p.totalDegree * q)) by ring]
  refine le_trans ?_ (Nat.mul_le_mul_left 3 (ht.trans (Nat.mul_le_mul_left 3 hn)))
  apply card_le_mul_card_image
  intro b _
  exact class_card (i := i) (a := b) h (cone_homogeneous (fun _ hm => support_deg hm))
    (cone_independent _ _ v) hq (fun x hx => hs x (mem_filter.mp hx).1)
    (hi.mono (filter_subset _ _)) (fun _ hx => (mem_filter.mp hx).2)

end CubicSurfaces
