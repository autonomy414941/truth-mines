module

public import TruthMines.Results.UniformSquarefree.Linear

/-! # Exact Euler product for a reduced residue class -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma affine_rho (a : ℕ) {q m : ℕ} (hm : 0 < m) (hc : m.Coprime q) :
    rho (affine a q) m = 1 := by
  let g (i : Fin m) : Fin m := ⟨(a + q*i.val) % m,Nat.mod_lt _ hm⟩
  have hg : Function.Injective g := by
    intro i j he
    have hu : a + q*i.val ≡ a + q*j.val [MOD m] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) hu)).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hg (⟨0,hm⟩ : Fin m)
  have he : (range m).filter (fun n => m ∣ value (affine a q) n) = {b.val} := by
    ext n
    rw [mem_filter,mem_range,value_affine,mem_singleton,Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hn,hz⟩
      have hh : g ⟨n,hn⟩ = g b := by rw [hb]; exact Fin.ext hz
      exact congrArg Fin.val (hg hh)
    · rintro rfl
      exact ⟨b.isLt,congrArg Fin.val hb⟩
  rw [rho_eq_card, he,card_singleton,Nat.cast_one]

lemma affine_density {a q k : ℕ} (hc : a.Coprime q) (hk : 0 < k) :
    density (affine a q) k = ∏' p : Nat.Primes,
      if p.val ∣ q then (1 : ℝ) else 1 - 1 / (p.val : ℝ)^k := by
  unfold TruthMines.Core.NumberTheory.PowerFree.density
  refine tprod_congr fun p => ?_
  unfold TruthMines.Core.NumberTheory.PowerFree.frequency
  split
  · rename_i h
    have hu (n : ℕ) : ¬ p.val^k ∣ value (affine a q) n := by
      rw [value_affine]
      intro hh
      have hd := (dvd_pow_self _ hk.ne').trans hh
      have ha := (Nat.dvd_add_left (dvd_mul_of_dvd_left h n)).mp hd
      exact p.property.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ha h)
    simp [rho_eq_card,hu]
  · rename_i h
    rw [affine_rho a (pow_pos p.property.pos _) ((p.property.coprime_iff_not_dvd.mpr h).pow_left _)]

end UniformSquarefree
