/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.SignedPermutation

/-!
# Attaining the factor eight

For third rank k take r primitive of order 8k and x any power r^a.
The two moving exponents a and 1-a have opposite parity. The second
and third factors add 2j and 4l to either exponent. Thus the squared
block weights run once through all 4k possibilities, independently of
a. A signed permutation gives the isomorphism of the whole tensors.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

variable {k : ℕ}

private def offset (a : Fin (8*k)) (i : Fin 2) : ℕ :=
  if i = 0 then a.val else 8*k+1-a.val

private def exponent (a : Fin (8*k)) (t : Block k) : ℕ :=
  offset a t.1 + (2*t.2.1.val + 4*t.2.2.val)

private def index (a : Fin (8*k)) (t : Block k) : Fin (4*k) :=
  ⟨exponent a t % (4*k), Nat.mod_lt _ (by have := a.isLt; omega)⟩

private lemma index_inj (a : Fin (8*k)) : Function.Injective (index a) := by
  rintro ⟨i,j,l⟩ ⟨i',j',l'⟩ h
  have he : offset a i + (2*j.val + 4*l.val) ≡
      offset a i' + (2*j'.val + 4*l'.val) [MOD 4*k] := congrArg Fin.val h
  have hi : i = i' := by
    have h2 := he.of_dvd (show 2 ∣ 4*k from ⟨2*k, by omega⟩)
    unfold Nat.ModEq offset at h2
    fin_cases i <;> fin_cases i' <;> simp at h2 ⊢ <;> omega
  subst i'
  have ht := (Nat.ModEq.add_left_cancel' _ he).eq_of_lt_of_lt (by omega) (by omega)
  have hj : j = j' := by omega
  have hl : l = l' := by omega
  rw [hj,hl]

private def numbering (a : Fin (8*k)) : Block k ≃ Fin (4*k) :=
  Equiv.ofBijective (index a) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨index_inj a,by simp [Block]; omega⟩)

private def second (r : Circle) (j : Fin 2) := (r^(2*j.val))⁻¹
private def third (r : Circle) (l : Fin k) := r^(4*l.val)

private lemma first_power (r : Circle) (hr : r^(8*k) = 1) (a : Fin (8*k)) (i : Fin 2) :
    inducing (r^a.val) r i = r^offset a i := by
  fin_cases i
  · rfl
  · change r / r^a.val = r^(8*k+1-a.val)
    apply (div_eq_iff_eq_mul).mpr
    rw [← pow_add, Nat.sub_add_cancel (by omega), pow_succ, hr, one_mul]

private lemma squared_weight (r : Circle) (hr : r^(8*k) = 1) (a : Fin (8*k)) (t : Block k) :
    (weight (inducing (r^a.val) r) (second r) (third r) t : ℂ)^2 =
      (((r^2)^((numbering a t).val) : Circle) : ℂ) := by
  have h4 : (r^2)^(4*k) = 1 := by rw [← pow_mul, show 2*(4*k) = 8*k by omega,hr]
  rw [← Circle.coe_pow]
  congr 1
  unfold weight ratio second third
  rw [first_power r hr, div_inv_eq_mul, mul_assoc,mul_comm (r^(4*_)), ← pow_add, ← pow_add]
  change (r^(exponent a t))^2 = (r^2)^(exponent a t % (4*k))
  refine Eq.trans ?_ (pow_eq_pow_mod (exponent a t) h4)
  exact (pow_mul r (exponent a t) 2).symm.trans
    ((congrArg (fun m : ℕ => r^m) (Nat.mul_comm _ _)).trans (pow_mul r 2 _))

private lemma same_packet (ζ : Fifth) (r : Circle) (hr : r^(8*k) = 1) (a b : Fin (8*k)) :
    let A := triple ζ (inducing (r^a.val) r) (second r) (third (k := k) r)
    let B := triple ζ (inducing (r^b.val) r) (second r) (third (k := k) r)
    euler A = euler B ∧ euler A.dual = euler B.dual := by
  apply same_eulers _ _ _ _ _ ((numbering b).trans (numbering a).symm)
  intro t
  rw [squared_weight r hr,squared_weight r hr,Equiv.trans_apply,Equiv.apply_symm_apply]

public theorem cyclic_packet (ζ : Fifth) (k : ℕ) (hk : 0 < k) :
    ∃ (r : Circle) (w : Twists) (β : Fin k → Circle) (x : Fin (8*k) → Circle),
      Function.Injective x ∧ ∀ i j,
      let A := triple ζ (inducing (x i) r) w β
      let B := triple ζ (inducing (x j) r) w β
      euler A = euler B ∧ euler A.dual = euler B.dual := by
  have hn : 8*k ≠ 0 := by omega
  obtain ⟨c,hc⟩ : ∃ c : ℂ, IsPrimitiveRoot c (8*k) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hn⟩
  let r : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one hc.pow_eq_one hn)⟩
  have hr : r ^ (8*k) = 1 := by
    apply Circle.coe_injective
    rw [Circle.coe_pow,Circle.coe_one]
    exact hc.pow_eq_one
  refine ⟨r,second r,third r,fun a => r^a.val,?_,same_packet ζ r hr⟩
  intro i j h
  have he := congrArg (fun z : Circle => (z : ℂ)) h
  dsimp only at he
  rw [Circle.coe_pow, Circle.coe_pow] at he
  exact Fin.ext (hc.pow_inj i.isLt j.isLt he)

end TruthMines.Results.TripleProductFiberObstruction
