module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.PoleCone
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Surgery

/-!
# Simultaneous lifts on the moving sphere

Every old cone uses the same change of exterior coordinates as the
overlap with the modified disk. On a common exterior value the
choice of sign is immaterial for the unordered pair.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

variable {u : ℝ} {a b d ρ : ℂ} {G H f : ℂ → ℂ} {X Y : ℂ → A}
    {I F : ℂ × ℂ → ℂ × ℂ}

theorem projects_unique {t c l r l' r' : ℂ} (h : Projects a b d G t c l r)
    (h' : Projects a b d G t c l' r') :
    l = l' ∧ r = r' ∨ l = r' ∧ r = l' := by
  obtain ⟨x,hx,_,_,rfl,rfl⟩ := h
  obtain ⟨y,hy,_,_,rfl,rfl⟩ := h'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h|h
  · exact Or.inl (by rw [h];trivial)
  · exact Or.inr (by rw [h,neg_neg];trivial)

theorem projects_rotate {t c l r : ℂ} (h : Projects a b d G t c l r) :
    Projects b d a G t c l r := by
  obtain ⟨x,hx,ht,hc,rfl,rfl⟩ := h
  refine ⟨x,?_,ht,hc,(rotate _ _ _ _ _ _ _).symm,(rotate _ _ _ _ _ _ _).symm⟩
  rw [hx];unfold cub;ring

def FiniteCharts (a b d ρ : ℂ) (G : ℂ → ℂ) (X Y : ℂ → A) : Prop :=
  ∃ J l r, FiniteCone a b d ρ (initial ρ a) G X Y J l r

structure Sphere (u : ℝ) (a b d ρ : ℂ) (G H f : ℂ → ℂ) (X Y : ℂ → A)
    (I F : ℂ × ℂ → ℂ × ℂ) : Prop where
  fixed : RootAtZero a b d H
  reversed : RootAtInfinity a b d G
  moving : Surgery u a b d ρ H G f X Y I F
  cone₁ : FiniteCharts a b d ρ G X Y
  cone₂ : FiniteCharts b d a ρ G X Y
  cone₃ : FiniteCharts d a b ρ G X Y
  pole : ∃ J l r, PoleCone a b d ρ G X Y J l r

theorem sphere (hu : u^2 = u+1) (hp : 1 < u)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hf : Develop f) :
    ∃ G H, ∀ᶠ ρ in 𝓝[≠] (0:ℂ), ∃ X Y I F, Sphere u a b d ρ G H f X Y I F := by
  obtain ⟨G,hg⟩ := reversed_root a b d
  obtain ⟨H,hh⟩ := central_root ha hb hd
  refine ⟨G,H,?_⟩
  filter_upwards [self_mem_nhdsWithin,surgery hu hp ha hb hd hh hg hf] with ρ hr h
  obtain ⟨X,Y,I,F,h⟩ := h
  have he := h.outer.self_of_nhds
  refine ⟨X,Y,I,F,hh,hg,h,?_,?_,?_,pole_cone hr hg he h.second h.second_init⟩
  · exact finite_cone ha hab had hg he h.second h.second_init (h.marks a (by simp))
  · exact finite_cone hb hbd hab.symm (root_rotates hg) he h.second h.second_init
      (h.marks b (by simp))
  · exact finite_cone hd had.symm hbd.symm (root_rotates (root_rotates hg)) he
      h.second h.second_init (h.marks d (by simp))

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
