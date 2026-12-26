module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TangentialFields
public import TruthMines.Results.SubextremalKerrHorizonGluing.PositiveFields

/-!
# Null index weights and exact Sobolev losses
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-!
Assign weights 2, 0, 1, 1 to the coordinate covectors. The metric itself
has weight −2. A negative total weight encodes vanishing on the face.
Products therefore respect addition of weights even when an individual
factor lies beyond the available Sobolev scale.
-/

def wt (i : Fin 4) : ℤ := if i = 0 then 2 else if i = 1 then 0 else 1

@[simp] lemma wt_zero : wt 0 = 2 := rfl
@[simp] lemma wt_one : wt 1 = 0 := rfl
@[simp] lemma wt_two : wt 2 = 1 := rfl
@[simp] lemma wt_three : wt 3 = 1 := rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

def Vanish (P : Patch) (f : Field X) := ∀ᶠ q in P.near X, f q.1 q.2 = 0

structure Order (P : Patch) (s : ℕ) (a : ℤ) (f : Field X) : Prop where
  vanish : a < 0 → Vanish P f
  rep : ∀ r : ℕ, a + r ≤ s → Rep P r f

namespace Order

lemma of_vanish (h : Vanish P f) : Order P s a f := by
  refine ⟨fun _ => h,fun _ _ => (Rep.const 0).congr ?_⟩
  exact h.mono fun q hq => hq.symm

lemma zero : Order P s a (fun (_ : X) _ => 0) :=
  of_vanish (Eventually.of_forall fun _ => rfl)

lemma of_rep (hf : Rep P r f) (h : 0 ≤ a) (h' : s ≤ a + r) : Order P s a f :=
  ⟨fun hneg => (not_le.mpr hneg h).elim,fun k hk => hf.lower (by omega)⟩

lemma const (c : ℝ) : Order P s 0 (fun (_ : X) _ => c) :=
  of_rep (r := s) (Rep.const _) le_rfl (by omega)

lemma congr (h : Order P s a f) (he : ∀ᶠ q in P.near X, f q.1 q.2 = g q.1 q.2) :
    Order P s a g := by
  refine ⟨fun ha => ?_,fun r hr => (h.rep r hr).congr he⟩
  exact ((h.vanish ha).and he).mono fun q e => e.2.symm.trans e.1

lemma mono (h : Order P s a f) (hab : a ≤ b) : Order P s b f :=
  ⟨fun hb => h.vanish (hab.trans_lt hb),fun r hr => h.rep r (by omega)⟩

lemma proj (h : Order P s a f) : Order P s a (fun x z => f x (projH4 z)) := by
  apply h.congr
  filter_upwards [near_face] with q hq
  rw [projH4_eq_self hq.2]

lemma add (hf : Order P s a f) (hg : Order P s a g) :
    Order P s a (fun x z => f x z + g x z) := by
  refine ⟨fun h => ?_, fun k hk => (hf.rep k hk).add (hg.rep k hk)⟩
  filter_upwards [hf.vanish h,hg.vanish h] with q u v
  rw [u,v,add_zero]

lemma sub (hf : Order P s a f) (hg : Order P s a g) :
    Order P s a (fun x z => f x z - g x z) := by
  refine ⟨fun h => ?_, fun k hk => (hf.rep k hk).sub (hg.rep k hk)⟩
  filter_upwards [hf.vanish h,hg.vanish h] with q u v
  rw [u,v,sub_zero]

lemma mul (hf : Order P s a f) (hg : Order P s b g) :
    Order P s (a+b) (fun x z => f x z * g x z) := by
  by_cases h : a < 0
  · apply of_vanish
    filter_upwards [hf.vanish h] with q u
    rw [u,zero_mul]
  by_cases k : b < 0
  · apply of_vanish
    filter_upwards [hg.vanish k] with q u
    rw [u,mul_zero]
  exact ⟨fun hn => by omega, fun r hr =>
    (hf.rep r (by omega)).mul (hg.rep r (by omega))⟩

lemma exp (hf : Order P s 0 f) : Order P s 0 (fun x z => Real.exp (f x z)) :=
  of_rep (hf.rep s (by omega)).exp le_rfl (by omega)

lemma inv (hf : Order P s 0 f) (h : Lower P f) :
    Order P s 0 (fun x z => (f x z)⁻¹) :=
  of_rep ((hf.rep s (by omega)).inv h) le_rfl (by omega)

end Order

omit [NormedSpace ℝ X] in
lemma Vanish.tangent (h : Vanish P f) (hd : Diff P f) {i : Fin 4} (hi : i ≠ 0) :
    Vanish P (partialField i f) := by
  apply near_iff.mpr
  filter_upwards [near_iff.mp h,near_iff.mp hd] with x h0 h1
  intro z hz
  have he : (fun w => f x (projH4 w)) =ᶠ[𝓝 z] (fun _ => 0 : Vec4 → ℝ) := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
    exact h0 _ (Patch.project hw)
  have hp := pderiv4_comp_projH4_ne_zero (z := z) (f := f x)
    (by rw [projH4_eq_self hz.2]; exact h1 z hz) hi
  rw [projH4_eq_self hz.2] at hp
  change pderiv4 i (f x) z = 0
  rw [← hp]
  unfold pderiv4
  rw [he.fderiv_eq,fderiv_const_apply]
  rfl

lemma Order.tangent (hf : Order P s a f) (hd : Diff P f) {i : Fin 4} (hi : i ≠ 0) :
    Order P s (a+wt i) (partialField i f) := by
  have hn : 0 ≤ wt i := by unfold wt; split_ifs <;> norm_num
  refine ⟨fun ha => (hf.vanish (by omega)).tangent hd hi,?_⟩
  intro r hr
  fin_cases i
  · exact (hi rfl).elim
  · exact (hf.rep r (by simp at hr; omega)).time hd
  · exact (hf.rep (r+1) (by simp at hr; omega)).angular hd true
  · exact (hf.rep (r+1) (by simp at hr; omega)).angular hd false

end TruthMines.SubextremalKerrHorizonGluing.Collar
