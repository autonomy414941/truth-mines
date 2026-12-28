module

public import TruthMines.Results.ZetaMultiplicity.TraceClass
public import TruthMines.Results.ZetaMultiplicity.NormTorus
public import TruthMines.Results.ZetaMultiplicity.TwoTori
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import TruthMines.Results.ZetaMultiplicity.RankTwo
import Mathlib.Tactic.Linarith

/-!
# A torus relation for projective class functions

A class function on PGL₂ pulled back to SL₂ differs from a function
of the trace only at the two central matrices. Keeping both correction
terms gives the difference between the identity and unipotent values.
-/

@[expose] public noncomputable section

open Finset Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

attribute [-instance] MonoidHom.fintypeRange MonoidHom.decidableMemRange in
theorem sum_hom_range (p : H →* G) (f : G → ℝ) :
    ∑ h : H, f (p h) = Nat.card H * classMean f p.range := by
  apply mul_left_cancel₀ (show (Nat.card p.range : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [mul_left_comm _ (Nat.card H : ℝ),mul_classMean]
  have hl (g : p.range) : ∑ h : H, f (p h * g.val) = ∑ h : H, f (p h) := by
    obtain ⟨_,x,rfl⟩ := g
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun h => by simp
  have hr (h : H) : ∑ g : p.range, f (p h * g.val) = ∑ g : p.range, f g.val :=
    Fintype.sum_equiv (Equiv.mulLeft (p.rangeRestrict h)) _ _ fun _ => rfl
  have he := sum_comm (s := (univ : Finset p.range)) (t := (univ : Finset H))
    (f := fun g h => f (p h * g.val))
  simpa only [hl,hr,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] using he

theorem sum_hom_map (p : H →* G) (f : G → ℝ) (K : Subgroup H) :
    ∑ h : K, f (p h.val) = Nat.card K * classMean f (K.map p) := by
  simpa only [MonoidHom.range_comp,subtype_range,MonoidHom.comp_apply,Subgroup.subtype_apply]
    using sum_hom_range (p.comp K.subtype) f

namespace Odd

open Split

variable {F : Type} [Field F] [Fintype F] [Fintype PGL(2,F)]
    (v : PGL(2,F) → ℝ) (hv : ∀ ⦃x y⦄, IsConj x y → v x = v y)

private def pull (t : F) : ℝ := v (project F (companion t))

include hv in
omit [Fintype F] [Fintype PGL(2,F)] in
private theorem central_value (h : (-1:F) ≠ 1) (g : SL(2,F)) :
    v (project F g) = pull v g.val.trace +
      (if g = 1 then v 1 - v (embed F (tr 1)) else 0) +
      (if g = -1 then v 1 - v (embed F (tr 1)) else 0) := by
  have hn : (-1 : SL(2,F)) ≠ 1 := fun e => h (congrArg (fun k : SL(2,F) => k 0 0) e)
  have he : project F (upper 1 1) ≠ 1 := by
    change embed F (tr 1) ≠ 1
    rw [← map_one (embed F),embed_injective.ne_iff,← tr_zero]
    exact tr_injective.ne one_ne_zero
  have hp (x : SL(2,F)) (hx : project F x ≠ 1) :
      pull v x.val.trace = v (project F x) := hv (companion_conj x hx)
  by_cases hg : project F g = 1
  · rcases project_eq_one.mp hg with rfl|rfl
    · have ht : (1 : SL(2,F)).val.trace = (upper 1 1 : SL(2,F)).val.trace := by
        simp [trace_fin_two,upper,one_add_one_eq_two]
      rw [ite_eq_left rfl,ite_eq_right hn.symm,map_one,ht,hp _ he]
      change _ = v (embed F (tr 1)) + _ + _
      ring
    · have ht : (-1 : SL(2,F)).val.trace = (-(upper 1 1) : SL(2,F)).val.trace := by
        change (-((1 : SL(2,F)).val)).trace = (-(upper 1 1 : SL(2,F)).val).trace
        rw [trace_neg,trace_neg]
        simp [trace_fin_two,upper,one_add_one_eq_two]
      rw [ite_eq_right hn,ite_eq_left rfl,project_neg,map_one,ht,
        hp _ (by rw [project_neg]; exact he),project_neg]
      change _ = v (embed F (tr 1)) + _ + _
      ring
  · have hh := not_or.mp (mt project_eq_one.mpr hg)
    rw [ite_eq_right hh.1,ite_eq_right hh.2,hp _ hg,add_zero,add_zero]

include hv in
private theorem trace_correction (h : (-1:F) ≠ 1) (K : Subgroup SL(2,F)) (hk : -1 ∈ K) :
    (Nat.card K : ℝ) * classMean v (K.map (project F)) =
      (∑ g : K, pull v g.val.val.trace) + 2 * (v 1 - v (embed F (tr 1))) := by
  rw [← sum_hom_map]
  simp_rw [central_value v hv h, sum_add_distrib,
    show ∀ g : K, g.val = 1 ↔ g = 1 from fun _ => ⟨fun he => Subtype.ext he,by rintro rfl; rfl⟩,
    show ∀ g : K, g.val = -1 ↔ g = ⟨-1,hk⟩ from fun _ => ⟨fun he => Subtype.ext he,by rintro rfl; rfl⟩]
  simp [two_mul,add_assoc]

omit [Fintype PGL(2,F)] in
theorem norm_card (h : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d) :
    Nat.card (normTorus d) = Fintype.card F + 1 := by
  have he := complementary_traces h hd (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    card_torus] at he
  rw [Nat.card_eq_fintype_card (α := Fˣ),Nat.card_eq_fintype_card (α := F),card_field F] at he
  exact_mod_cast (show (Nat.card (normTorus d) : ℝ) = Fintype.card F + 1 by
    rw [card_field F]
    push_cast at *
    linarith)

include hv in
theorem torus_means (h : ringChar F ≠ 2) (hn : (-1:F) ≠ 1) {d : F} (hd : ¬ IsSquare d) :
    (Fintype.card F : ℝ) * (classMean v ((torus F).map (project F)) +
      classMean v ((normTorus d).map (project F)) - 2*classMean v (project F).range) =
        4 * (v 1 - v (embed F (tr 1))) := by
  have hu := trace_correction v hv hn ⊤ (mem_top _)
  rw [Subgroup.card_top,Subgroup.map_top,← (Subgroup.topEquiv (G := SL(2,F))).symm.toEquiv.sum_comp,
    card_SL₂] at hu
  have hc := trace_correction v hv hn (torus F) ⟨-1, upper_neg_one⟩
  have hn' := trace_correction v hv hn (normTorus d) (neg_one_mem_norm d)
  rw [norm_card h hd] at hn'
  rw [card_torus,Fintype.card_units] at hc
  change _ = (∑ g : SL(2,F), pull v g.val.trace) + _ at hu
  rw [trace_sum] at hu
  have ht := complementary_traces h hd (pull v)
  have hp : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h₀ : (0:ℝ) < (Fintype.card F:ℝ)-1 := by linarith
  simp only [Nat.cast_mul,Nat.cast_sub Fintype.card_pos,Nat.cast_one,Nat.cast_add] at hu hc hn'
  apply mul_left_cancel₀ (show ((Fintype.card F:ℝ)-1)*((Fintype.card F:ℝ)+1) ≠ 0 by positivity)
  let q := (Fintype.card F:ℝ)
  linear_combination q*(q+1) * hc + q*(q-1) * hn' - 2*hu + q*(q-1)*ht

end Odd
end TruthMines.ZetaMultiplicity
