module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.TwoPrime

/-! # Two large prime diagonal entries for every non-upper-triangular Γ₀(N) matrix -/

@[expose] public section
noncomputable section
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

private theorem prime_translate (L : ℕ) {a c : ℤ} (hc : c ≠ 0) (h : IsCoprime a c) :
    ∃ (x : ℤ) (p : ℕ), L < p ∧ p.Prime ∧ (p : ℤ) = a+x*c := by
  have hq : c.natAbs ≠ 0 := by simpa using hc
  have ha : IsCoprime a (c.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 c with hh | hh
    · simpa [abs_of_nonneg hh] using h
    · rw [abs_of_nonpos hh]
      obtain ⟨r,s,e⟩ := h
      exact ⟨r,-s,by linear_combination e⟩
  obtain ⟨p,hp,hpP,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq L hq ha
  have hd := (Int.modEq_natAbs.mp he).symm.dvd
  obtain ⟨x,hx⟩ := hd
  exact ⟨x,p,hp,hpP,by linarith [mul_comm x c]⟩

/-- Explicit integral representatives for the prime comparison. Both primes exceed
an arbitrary threshold, allowing the excluded level and auxiliary integer. -/
theorem prime_diagonal_factorization {N : ℕ} (L : ℕ) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N)
    (hc : γ 1 0 ≠ 0) :
    ∃ (x y u v : ℤ) (p q : ℕ), L < p ∧ L < q ∧ p.Prime ∧ q.Prime ∧
      (q : ZMod N) = (γ 1 1 : ZMod N) ∧
      ∃ h : (p : ℤ)*q-u*((N : ℤ)*v)=1,
      translation x * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) * translation y =
        pairMatrix p q u ((N : ℝ)*v) (by exact_mod_cast h) := by
  let a := γ 0 0
  let b := γ 0 1
  let c := γ 1 0
  let d := γ 1 1
  have hdet : a*d-b*c=1 := by
    have e := γ.property; rw [Matrix.det_fin_two] at e; exact e
  have ha : IsCoprime a c := ⟨d,-b,by linear_combination hdet⟩
  have hd : IsCoprime d c := ⟨a,-b,by linear_combination hdet⟩
  obtain ⟨x,p,hp,hpP,hp'⟩ := prime_translate L hc ha
  obtain ⟨y,q,hq,hqP,hq'⟩ := prime_translate L hc hd
  have hmod : (c : ZMod N) = 0 := Gamma0_mem.mp hγ
  have hcN : (N : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hmod
  obtain ⟨l,hl⟩ := hcN
  let u := -(b+x*d+y*p)
  let v := -l
  have hv : (N : ℤ)*v = -c := by dsimp [v]; rw [hl]; ring
  have hqmod : (q : ZMod N) = (d : ZMod N) := by
    have e := congrArg (Int.castRingHom (ZMod N)) hq'
    change (↑(q : ℤ) : ZMod N) = ((d+y*c : ℤ) : ZMod N) at e
    push_cast at e
    simpa only [hmod, mul_zero, add_zero] using e
  have det' : (p : ℤ)*q - u*((N : ℤ)*v)=1 := by
    rw [hv,hq',hp']; dsimp [u]; rw [hp']; linear_combination hdet
  refine ⟨x,y,u,v,p,q,hp,hq,hpP,hqP,hqmod,det',?_⟩
  have hmat : γ.val = !![a,b;c,d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hr : ((p : ℕ) : ℝ) = (a : ℝ)+x*(c : ℝ) := by exact_mod_cast hp'
  have hs : ((q : ℕ) : ℝ) = (d : ℝ)+y*(c : ℝ) := by exact_mod_cast hq'
  have hc' : (N : ℝ)*(v : ℝ) = -(c : ℝ) := by exact_mod_cast hv
  have hu' : -(u : ℝ) = (b : ℝ)+x*(d : ℝ)+y*(p : ℝ) := by dsimp [u]; push_cast; ring
  apply Subtype.ext
  change (!![1,(x : ℝ);0,1] : Matrix (Fin 2) (Fin 2) ℝ) * γ.val.map (Int.castRingHom ℝ) *
      !![1,(y : ℝ);0,1] = !![(p : ℝ),-(u : ℝ);-((N : ℝ)*v),(q : ℝ)]
  have mm : (!![a,b;c,d].map (Int.castRingHom ℝ)) = !![(a : ℝ),(b : ℝ);(c : ℝ),(d : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hmat, mm, hu', hc', hr, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
