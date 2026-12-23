module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.Framing

/-!
# Strictness over nilpotent parameters

If a subcomplex admits filtered primitives for all of its exact
elements on the central fibre, every framed deformation stable
under the same differential satisfies base change for the sum of
the subcomplex and the exact cochains. The proof improves a primitive
one power of the parameter ideal at a time. No dimension bound is used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Framing
open TensorProduct

variable {K B V : Type*} [Field K] [CommRing B] [Algebra K B] [AddCommGroup V] [Module K V]
  {m J S : Ideal B} {x y : B ⊗[K] V}
  {N : Submodule K V} {W : Submodule K (B ⊗[K] V)}
  (F : Framing m N W) {d : V →ₗ[K] V}
  (hd : N ⊓ LinearMap.range d ≤ N.map d)
  (hw : ∀ a ∈ W, d.lTensor B a ∈ W)

include F hd hw in
/-- Reduction of an exact term one step further in the parameter ideal.
The adjustment is a boundary inside the varying subcomplex. -/
theorem improve (hx : x ∈ coefficients J (⊤ : Submodule K V))
    (hy : y ∈ W) (hs : y ∈ coefficients S (⊤ : Submodule K V))
    (he : x - y ∈ LinearMap.range (d.lTensor B)) :
    ∃ w ∈ W, w ∈ coefficients (S*m ⊔ J) (⊤ : Submodule K V) ∧
      x - w ∈ LinearMap.range (d.lTensor B) := by
  have ht (l : B →ₗ[K] K) (hl : ∀ a ∈ S*m ⊔ J, l a = 0) :
      extract B l y ∈ N ⊓ LinearMap.range d := by
    have hf := coefficients.extract_zero (F.close hs) l (fun a ha =>
      hl a (Submodule.mem_sup_left ha))
    rw [map_sub,sub_eq_zero] at hf
    refine ⟨hf ▸ coefficients.extract_mem l ((F.mem y).mp hy), ?_⟩
    obtain ⟨a,ha⟩ := he
    have e := congrArg (extract B l) ha
    rw [extract_lTensor,map_sub,coefficients.extract_zero hx l (fun b hb =>
      hl b (Submodule.mem_sup_right hb)),zero_sub] at e
    exact ⟨-extract B l a,by rw [map_neg,e,neg_neg]⟩
  obtain ⟨u,hu,hu'⟩ := coefficients.degree_representative hd hs ht
  have huu := coefficients.mono le_rfl (le_top : N ≤ ⊤) hu
  have hm : F.g.symm u ∈ W :=
    (F.mem _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact coefficients.mono le_top le_rfl hu)
  refine ⟨y - d.lTensor B (F.g.symm u), W.sub_mem hy (hw _ hm),?_,?_⟩
  · have e := coefficients.map_mem (V := ⊤) d (fun _ _ => Submodule.mem_top) (F.close_symm huu)
    have h := Submodule.sub_mem _ hu' (coefficients.mono le_sup_left le_rfl e)
    rwa [map_sub, sub_sub_sub_cancel_right] at h
  · rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact Submodule.add_mem _ he (LinearMap.mem_range_self _ _)

include F hd hw in
theorem refine_to_kernel (hn : IsNilpotent m) (h : Small m J)
    (hx : x ∈ coefficients J (⊤ : Submodule K V))
    (hy : y ∈ W) (he : x - y ∈ LinearMap.range (d.lTensor B)) :
    ∃ w ∈ coefficients J N, x - w ∈ LinearMap.range (d.lTensor B) := by
  have step (n : ℕ) :
      ∃ w ∈ W, w ∈ coefficients (m^n ⊔ J) (⊤ : Submodule K V) ∧
        x - w ∈ LinearMap.range (d.lTensor B) := by
    induction n with
    | zero =>
      refine ⟨y,hy,?_,he⟩
      rw [pow_zero,Ideal.one_eq_top,top_sup_eq]
      exact coefficients.all _
    | succ n ih =>
      obtain ⟨a,ha,ha',he⟩ := ih
      have e := F.improve hd hw hx ha ha' he
      rwa [Ideal.sup_mul, show J*m = ⊥ by rw [mul_comm,h.annihilated],
        sup_bot_eq, ← pow_succ] at e
  obtain ⟨n,he⟩ := hn
  have e := step n
  rw [he,Ideal.zero_eq_bot,bot_sup_eq] at e
  obtain ⟨a,ha,ha',he⟩ := e
  exact ⟨a,by rw [← F.special h]; exact ⟨ha,ha'⟩,he⟩

include F hd hw in
theorem strict (hn : IsNilpotent m) (h : Small m J) :
    (W ⊔ LinearMap.range (d.lTensor B)) ⊓ coefficients J (⊤ : Submodule K V) =
      coefficients J (N ⊔ LinearMap.range d) := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨hx,hx'⟩
    apply coefficients.of_extract hx'
    intro l
    obtain ⟨y,hy,a,ha,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z,hz,⟨u,hu⟩⟩ := F.refine_to_kernel hd hw hn h hx' hy
      (by rw [← he,add_sub_cancel_left]; exact ha)
    have e := congrArg (extract B l) hu
    rw [extract_lTensor,map_sub] at e
    rw [← sub_add_cancel (extract B l x) (extract B l z), ← e, add_comm]
    exact Submodule.add_mem_sup (coefficients.extract_mem l hz) (LinearMap.mem_range_self _ _)
  · intro a ha
    refine ⟨?_,coefficients.mono le_rfl le_top ha⟩
    apply coefficients.induction ha
    · intro b hb r hr
      obtain ⟨u,hu,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hr
      rw [tmul_add]
      have h₁ := coefficients.tmul hb hu
      rw [← F.special h] at h₁
      exact Submodule.add_mem_sup h₁.1 ⟨b ⊗ₜ[K] v,by rw [LinearMap.lTensor_tmul]⟩
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb

end TruthMines.Core.Geometry.Hodge.Semiregularity.Framing
