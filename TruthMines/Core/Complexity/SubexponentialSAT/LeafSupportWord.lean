module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafSupportEvaluation

/-! The ternary word is exactly a nested pair of supports. Its number
of digits equal to one is the exponent of the inclusion-exclusion
sign. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification
open scoped BigOperators Polynomial Classical

def supportH (d : ℕ) (xs : List ℕ) : Finset (Fin d) :=
  univ.filter (fun i => xs[i.val]?.getD 0≠0)
def supportU (d : ℕ) (xs : List ℕ) : Finset (Fin d) :=
  univ.filter (fun i => xs[i.val]?.getD 0=2)

theorem supportSub (d : ℕ) (xs : List ℕ) : supportU d xs⊆supportH d xs := by
  intro i hi
  simp [supportU,supportH] at hi ⊢
  omega

theorem supportH_word {d : ℕ} (H U : Finset (Fin d)) : supportH d (supportPairWord H U)=H := by
  ext i
  simp only [supportH,mem_filter,mem_univ,true_and]
  have he := (BoundedLanguage.Expression.ArraySpec.ofFn (fun i : Fin d => if i∈H then if i∈U then 2 else 1 else 0)).value i
  change (supportPairWord H U)[i.val]?.getD 0=(if i∈H then if i∈U then 2 else 1 else 0) at he
  rw [he]
  by_cases h : i∈H <;> by_cases h' : i∈U <;> simp [h,h']

theorem supportU_word {d : ℕ} (H U : Finset (Fin d)) (h : U⊆H) : supportU d (supportPairWord H U)=U := by
  ext i
  simp only [supportU,mem_filter,mem_univ,true_and]
  have he := (BoundedLanguage.Expression.ArraySpec.ofFn (fun i : Fin d => if i∈H then if i∈U then 2 else 1 else 0)).value i
  change (supportPairWord H U)[i.val]?.getD 0=(if i∈H then if i∈U then 2 else 1 else 0) at he
  rw [he]
  by_cases hu : i∈U
  · simp [hu,h hu]
  · by_cases hh : i∈H <;> simp [hu,hh]

theorem support_decode {d : ℕ} (xs : List ℕ) (hl : xs.length=d) (hv : radixValid 3 xs) :
    supportPairWord (supportH d xs) (supportU d xs)=xs := by
  obtain ⟨H,U,hs,_,he⟩ := exists_supportPairWord hl hv
  rw [←he,supportH_word,supportU_word H U hs]

theorem supportOneCount {d : ℕ} (H U : Finset (Fin d)) (hsub : U⊆H) :
    (∑ i∈range d,if (supportPairWord H U)[i]?.getD 0=1 then 1 else 0) = H.card-U.card := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he (i : Fin d) : (if (supportPairWord H U)[i.val]?.getD 0=1 then (1:ℕ) else 0)=
      if i∈H \ U then 1 else 0 := by
    have h := (BoundedLanguage.Expression.ArraySpec.ofFn (fun i : Fin d => if i∈H then if i∈U then 2 else 1 else 0)).value i
    change (supportPairWord H U)[i.val]?.getD 0=(if i∈H then if i∈U then 2 else 1 else 0) at h
    rw [h]
    by_cases h1 : i∈H <;> by_cases h2 : i∈U <;> simp [h1,h2]
  simp_rw [he]
  rw [←sum_filter]
  simp only [sum_const, nsmul_eq_mul,mul_one]
  have he' : (univ.filter fun i : Fin d => i∈H \ U)=H \ U := by ext x; simp
  rw [he',card_sdiff_of_subset hsub]
  simp

theorem negOnePow_mod {p : ℕ} (n : ℕ) : (-1 : ZMod p)^n=(-1 : ZMod p)^(n%2) := by
  calc
    (-1 : ZMod p)^n=(-1 : ZMod p)^(n%2+2*(n/2)) := by rw [Nat.mod_add_div]
    _=(-1 : ZMod p)^(n%2) := by rw [pow_add,pow_mul]; simp

noncomputable def supportSpecOfWord {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (xs : List ℕ) :
    SupportSpec C R :=
  ⟨t,supportH d xs,supportU d xs,supportSub d xs⟩

noncomputable def supportWordJet {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (p j : ℕ)
    (xs : List ℕ) : ZMod p :=
  (-1 : ZMod p)^((supportH d xs).card-(supportU d xs).card)*
    (ringGroupedSum (S:=ZMod p) (familyIncidences C.G) C.L R t (supportH d xs) (supportU d xs)).coeff j

theorem supportWordJet_sum {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (p j : ℕ) :
    (∑ xs∈validRadixWords 3 d j,supportWordJet C R t p j xs)=
      ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j := by
  rw [←supportPairWord_image d j,sum_image]
  · unfold supportPairs ringSeparatedJet
    rw [sum_sigma']
    apply sum_congr rfl
    intro z hz
    have hz' : z.2⊆z.1 := mem_powerset.mp (mem_sigma.mp hz).2
    simp only [supportWordJet,supportH_word,supportU_word z.1 z.2 hz']
  · intro x hx y hy he
    have hX : x.2⊆x.1 := mem_powerset.mp (mem_sigma.mp hx).2
    have hY : y.2⊆y.1 := mem_powerset.mp (mem_sigma.mp hy).2
    have h1 := congrArg (supportH d) he
    have h2 := congrArg (supportU d) he
    rw [supportH_word,supportH_word] at h1
    rw [supportU_word _ _ hX,supportU_word _ _ hY] at h2
    cases x with
    | mk a b => cases y with
      | mk c e =>
        dsimp at h1 h2
        subst c; subst e; rfl

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
