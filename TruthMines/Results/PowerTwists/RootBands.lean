module

public import TruthMines.Results.PowerTwists.Representation
public import TruthMines.Results.RationalTwists.Intervals

/-!
# Congruence bands at a fixed denominator

For monic F every divisor of the primitive form value is coprime
to the denominator. The numerator therefore belongs to one of the
ordinary root classes of F scaled by that denominator.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} {p : Point} {q : ℕ}

private lemma bin_one (F : ℤ[X]) (x : ZMod q) :
    bin F F.natDegree x 1 = (F.map (Int.castRingHom (ZMod q))).eval x := by
  rw [bin,eval_map,eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
  simp

private lemma root_class (hF : F.Monic) (hp : prim p) (hq : 0 < q)
    (hd : q ∣ magnitude F p) :
    ∃ n ∈ (range q).filter (fun n => q ∣ value F n), p.1 ≡ (n:ℤ)*p.2 [ZMOD (q:ℤ)] := by
  let : NeZero q := ⟨hq.ne'⟩
  have hc := (Nat.Coprime.of_dvd_left hd (monic_coprime hF hp)).symm
  let u := ZMod.unitOfCoprime _ hc
  have hu : (u : ZMod q) = p.2 := by
    unfold u
    rw [ZMod.coe_unitOfCoprime,Nat.cast_natAbs,abs_of_pos hp.1]
  let x := (↑u⁻¹ : ZMod q) * (p.1:ZMod q)
  have he : (u:ZMod q) * x = p.1 := by
    unfold x
    rw [← mul_assoc,Units.mul_inv,one_mul]
  refine ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩,?_⟩
  · rw [certifies,ZMod.natCast_zmod_val,← bin_one]
    apply (u.isUnit.pow F.natDegree).mul_right_inj.mp
    rw [mul_zero,← bin_scale,he,mul_one,hu,← cast_form,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hd
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ← hu,mul_comm,he]

theorem root_bands (hF : F.Monic) (hq : 0 < q) (b : ℤ) (S : Finset ℝ)
    {W : ℝ} (hw : (q:ℝ) ≤ W) :
    Bound (fun p => prim p ∧ p.2 = b ∧ q ∣ magnitude F p ∧
      ∃ t ∈ S, |(p.1:ℝ)-t*b| ≤ W) (rho F q * (#S * (4*W/q))) := by
  let R (n : ℕ) (t : ℝ) (a : ℤ) := a ≡ (n:ℤ)*b [ZMOD (q:ℤ)] ∧ |(a:ℝ)-t*b| ≤ W
  have hb (n : ℕ) (t : ℝ) (_ : t ∈ S) : Bound (R n t) (4*W/q) :=
    band hq _ _ hw
  rw [rho_eq_card]
  apply ((Bound.uniform (fun n (_ : n ∈ (range q).filter (fun n => q ∣ value F n)) =>
    Bound.uniform (hb n))).map (fun a => (a,b))).mono
  rintro p ⟨hp,rfl,hd,t,ht,he⟩
  obtain ⟨n,hn,hu⟩ := root_class hF hp hq hd
  exact ⟨p.1,⟨n,hn,t,ht,hu,he⟩,rfl⟩

end PowerTwists
