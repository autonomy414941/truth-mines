module

public import TruthMines.Results.DihedralPoints.Triples

/-!
# Four signed points per positive triple
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset TruthMines.Core.NumberTheory.ABC.Effective
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {B : ℝ} {f : Form} {t s : RawTriple} {b c : Signs}

lemma point_inj (hk : 0 < k) (ht : t ∈ slice k B f) (hs : s ∈ slice k B f)
    (he : toPoint f t b = toPoint f s c) : t = s ∧ b = c := by
  obtain ⟨hx,hy⟩ := pack_injective _ he
  have ha := congrArg Int.natAbs hx
  have hb := congrArg Int.natAbs hy
  rw [abs_signed,abs_signed] at ha hb
  obtain ⟨hx₁,hy₁,_⟩ := equations hk ht
  obtain ⟨hx₂,hy₂,_⟩ := equations hk hs
  have hf : t.1 = s.1 := by rw [← hx₁,ha,hx₂]
  have hg : t.2.1 = s.2.1 := by rw [← hy₁,hb,hy₂]
  have ht' := (mem_slice.mp ht).1.1.2.2.1
  have hs' := (mem_slice.mp hs).1.1.2.2.1
  have hh : t.2.2 = s.2.2 := by rw [← ht',← hs',hf,hg]
  have h : t = s := Prod.ext hf (Prod.ext hg hh)
  subst s
  exact ⟨rfl,Prod.ext (signed_inj (root_pos ..) hx) (signed_inj (root_pos ..) hy)⟩

lemma point_surj (hk : 0 < k) (hf : Reduced k f) {α : O f} (h : Signed f k B α)
    (hr : Regular α) : ∃ t ∈ slice k B f, ∃ b, toPoint f t b = α := by
  obtain ⟨x,y,z,hp,hB,rfl⟩ := h
  obtain ⟨hx,hy⟩ := (regular_pack ..).mp hr
  obtain ⟨ha,hb,hc⟩ := hf
  let t : RawTriple := (f.a * x.natAbs^2,f.b * y.natAbs^2,f.c * z^k)
  have he := identify (by decide : 0 < 2) f.ha hx ha
  have hg := identify (by decide : 0 < 2) f.hb hy hb
  have hj := identify hk f.hc hp.pos hc
  refine ⟨t,mem_slice.mpr ⟨?_,hB,Form.ext he.1 hg.1 hj.1⟩,
    (decide (x < 0),decide (y < 0)),?_⟩
  · exact ⟨⟨Nat.mul_pos f.ha (pow_pos hx _),Nat.mul_pos f.hb (pow_pos hy _),hp.eq,hp.prim⟩,
      ha.full f.ha _,hb.full f.hb _,hc.full f.hc _⟩
  · simp only [t,toPoint,he.2,hg.2,signed_abs]

lemma slice_four (hk : 0 < k) (hf : Reduced k f) (B : ℝ) :
    #(slice k B f) * 4 = #((signed f k B).filter Regular) := by
  have hc : #(univ : Finset Signs) = 4 := by simp
  rw [← hc,← card_product]
  apply card_bij (fun p _ => toPoint f p.1 p.2)
  · intro p hp
    rw [mem_filter,mem_signed]
    exact point_of_triple hk (mem_product.mp hp).1 _
  · intro u hu v hv e
    have hh := point_inj hk (mem_product.mp hu).1 (mem_product.mp hv).1 e
    exact Prod.ext hh.1 hh.2
  · intro α hα
    rw [mem_filter,mem_signed] at hα
    obtain ⟨t,ht,b,hb⟩ := point_surj hk hf hα.1 hα.2
    exact ⟨(t,b),mem_product.mpr ⟨ht,mem_univ _⟩,hb⟩

end DihedralPoints
