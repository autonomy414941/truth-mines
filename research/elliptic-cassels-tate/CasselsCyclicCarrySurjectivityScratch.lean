import CasselsCyclicCarryNormKernelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicCarrySurjectivityScratch

open CategoryTheory Rep groupCohomology
open CasselsCyclicBarNormScratch CasselsCyclicCarryScratch CasselsBarH2CarryClassScratch
open scoped BigOperators

variable {G : Type} [Group G] (A : Rep ℤ G) {n : ℕ} [NeZero n]
variable (q : G →* Multiplicative (ZMod n)) (g : G) (hq : q g = Multiplicative.ofAdd 1)
variable (hg : g^n = 1) (hInj : Function.Injective q)

include hq hInj in
private theorem exponent_reconstitutes (s : G) : g ^ (q s).toAdd.val = s := by
  apply hInj
  apply Multiplicative.toAdd.injective
  rw [map_pow,hq]
  change (q s).toAdd.val • (1 : ZMod n) = _
  simp

private def barPrefix (c : cocycles₂ A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range k, c (g^j,g)

private theorem barPrefix_succ (c : cocycles₂ A) (k : ℕ) :
    barPrefix A g c (k+1) = barPrefix A g c k + c (g^k,g) :=
  Finset.sum_range_succ _ _

omit [NeZero n] in
include hg in
private theorem barPrefix_block (c : cocycles₂ A) (k j : ℕ) :
    barPrefix A g c (n*k+j) = barPrefix A g c (n*k) + barPrefix A g c j := by
  unfold barPrefix
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_add,pow_mul,hg,one_pow,one_mul]

include hg in
private theorem barPrefix_reduced (c : cocycles₂ A) (j : ℕ) :
    barPrefix A g c j = barPrefix A g c (j%n) + (j/n) • barPrefix A g c n := by
  have hRep (k : ℕ) : barPrefix A g c (n*k) = k • barPrefix A g c n := by
    induction k with
    | zero => simp [barPrefix]
    | succ k ih => rw [Nat.mul_succ,barPrefix_block A g hg,ih,succ_nsmul]
  calc
    barPrefix A g c j = barPrefix A g c (n*(j/n) + j%n) :=
      congrArg (barPrefix A g c) ((add_comm _ _).trans (Nat.mod_add_div j n)).symm
    _ = _ := by rw [barPrefix_block A g hg,hRep,add_comm]

private theorem cocycle_prefix_formula (c : cocycles₂ A) (i j : ℕ) :
    c (g^i,g^j) = barPrefix A g c (i+j) - barPrefix A g c i -
      A.ρ (g^i) (barPrefix A g c j) + A.ρ (g^i) (c (1,1)) := by
  induction j with
  | zero =>
    simp only [pow_zero,add_zero,barPrefix,Finset.sum_range_zero,map_zero,sub_self,zero_add]
    exact cocycles₂_map_one_snd c _
  | succ j ih =>
    have hs := (mem_cocycles₂_iff _).1 c.prop (g^i) (g^j) g
    rw [← pow_add,← pow_succ] at hs
    change c (g^i,g^(j+1)) = barPrefix A g c (i+(j+1)) - barPrefix A g c i -
      A.ρ (g^i) (barPrefix A g c (j+1)) + A.ρ (g^i) (c (1,1))
    rw [← Nat.add_assoc,barPrefix_succ A g c (i+j),barPrefix_succ A g c j,map_add]
    calc
      _ = c (g^(i+j),g) + c (g^i,g^j) - A.ρ (g^i) (c (g^j,g)) :=
        (eq_sub_iff_add_eq).2 ((add_comm _ _).trans hs.symm)
      _ = _ := by rw [ih]; abel

include hq hg hInj in
/-- Every native class on the specified finite cyclic group is one of
the positive carry classes. The same explicit representative that
proved the cyclic norm kernel is therefore available for arbitrary
global relative Brauer classes in a cyclic extension. -/
theorem exists_carry_representative (x : H2 A) :
    ∃ a : A, ∃ ha : ∀ s, A.ρ s a = a, x = H2π A (carryCocycle A q a ha) := by
  refine H2_induction_on x (fun c => ?_)
  let z := barPrefix A g c n
  have hFix : A.ρ g z = z := by
    have h (s t u : G) :=
      (mem_cocycles₂_def _).1 c.prop s t u
    exact bar_cocycle_fixed (fun s => (A.ρ s).toAddMonoidHom) g hg (fun s t => c (s,t)) h
  have hP (k : ℕ) : A.ρ (g^k) z = z := by
    induction k with
    | zero => rw [pow_zero,map_one,Module.End.one_apply]
    | succ k ih =>
      rw [pow_succ',map_mul,Module.End.mul_apply,ih,hFix]
  have hz (s : G) : A.ρ s z = z :=
    (congrArg (fun t => A.ρ t z) (exponent_reconstitutes q g hq hInj s)).symm.trans (hP _)
  refine ⟨z,hz,(H2π_eq_iff _ _).2 ?_⟩
  let b (s : G) := c (1,1) - barPrefix A g c (q s).toAdd.val
  refine ⟨b,funext fun ⟨s,t⟩ => ?_⟩
  let i := (q s).toAdd.val
  let j := (q t).toAdd.val
  have hs : g^i = s := exponent_reconstitutes q g hq hInj s
  have ht : g^j = t := exponent_reconstitutes q g hq hInj t
  have hMod : (q (s*t)).toAdd.val = (i+j)%n := by
    rw [map_mul]
    exact ZMod.val_add ..
  have hF := cocycle_prefix_formula A g c i j
  rw [hs,ht,barPrefix_reduced A g hg c (i+j)] at hF
  change A.ρ s (c (1,1) - barPrefix A g c j) -
    (c (1,1) - barPrefix A g c (q (s*t)).toAdd.val) +
      (c (1,1) - barPrefix A g c i) =
    c (s,t) - (((i+j)/n : ℕ) : ℤ) • z
  rw [hMod,map_sub,natCast_zsmul,hF]
  abel

#print axioms exists_carry_representative

end CasselsCyclicCarrySurjectivityScratch
