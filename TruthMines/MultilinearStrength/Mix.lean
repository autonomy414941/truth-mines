import TruthMines.MultilinearStrength.Exterior

/-! Pair two copies of the Klein quadric. The mixing operation preserves
the sum of Pfaffians up to a factor of two. -/

namespace TruthMines.MultilinearStrength
open Finset Module TruthMines.Core.Algebra.PolynomialStrength
noncomputable section

variable {R : Type} [CommRing R]

def blades (x y : V R) : Double R := (blade x.1 y.1, blade x.2 y.2)

def mix (p : Double R) : Double R := (p.1 + p.2.swap, p.1.swap - p.2)

def both (u v : Double R) := pol u.1 v.1 + pol u.2 v.2

def block (x y z w : V R) := both (mix (blades x y)) (blades z w)

theorem cancellation (x y : V R) :
    pf (mix (blades x y)).1 + pf (mix (blades x y)).2 = 0 := by
  rw [mix, pf_mix]
  simp [blades,pf_blade]

theorem six (x y z w : V R) :
    let a := mix (blades x y) + blades z w
    block x y z w = pf a.1 + pf a.2 := by
  dsimp only [block,both,Prod.fst_add,Prod.snd_add]
  rw [pf_add,pf_add]
  have h := cancellation x y
  have h₁ : pf (blades z w).1 = 0 := pf_blade _ _
  have h₂ : pf (blades z w).2 = 0 := pf_blade _ _
  rw [h₁,h₂,add_zero,add_zero,add_add_add_comm,h,zero_add]

variable {K : Type} [Field K]

def raw (x : V K) : V K →ₗ[K] Double K :=
  (exterior x.1).prodMap (exterior x.2)

def mixing : Double K →ₗ[K] Double K where
  toFun := mix
  map_add' := by intros; simp [mix,add_add_add_comm,add_sub_add_comm]
  map_smul' := by intros; simp [mix,smul_add,smul_sub]

def out (x : V K) : V K →ₗ[K] Double K := mixing.comp (raw x)

def first (x : V K) : V K →ₗ[K] W K := (LinearMap.fst K _ _).comp (out x)
def second (x : V K) : V K →ₗ[K] W K := (LinearMap.snd K _ _).comp (out x)

@[simp] theorem raw_apply (x y : V K) : raw x y = blades x y := rfl
@[simp] theorem mixing_apply (p : Double K) : mixing p = mix p := rfl
@[simp] theorem out_apply (x y : V K) : out x y = mix (blades x y) := rfl

theorem first_apply (x y : V K) :
    first x y = blade x.1 y.1 + (blade x.2 y.2).swap := rfl

theorem second_apply (x y : V K) :
    second x y = (blade x.1 y.1).swap - blade x.2 y.2 := rfl

theorem mix_twice (p : Double K) : mix (mix p) = (2 : K) • p := by
  ext i <;> simp [mix,two_smul]

def pairing (K : Type) [Field K] : LinearMap.BilinForm K (Double K) :=
  let b := pair (Fin 3) K
  LinearMap.mk₂ K (fun u v : Double K => b u.1 v.1 + b u.2 v.2)
    (by intros; simp [add_add_add_comm]) (by intros; simp [mul_add])
    (by intros; simp [add_add_add_comm]) (by intros; simp [mul_add])

@[simp] theorem pairing_apply (u v : Double K) : pairing K u v = both u v := rfl

theorem block_alt (x y z w : V K) : block y x z w = -block x y z w := by
  have he : blades y x = -blades x y := by simp [blades,blade_alt x.1 y.1,blade_alt x.2 y.2]
  change both (mixing (blades y x)) _ = -both (mixing (blades x y)) _
  rw [he,map_neg]
  rw [← pairing_apply,← pairing_apply,map_neg,LinearMap.neg_apply]

end
end TruthMines.MultilinearStrength
