module

public import TruthMines.Results.RadoBoundedness.PadicColoring
public import Mathlib.Tactic.LinearCombination

/-!
# Eleven colours from the second ternary digit

The valuation parity and unit part modulo nine have twelve possible values.
For three unit coefficients whose subset sums are nonzero modulo nine, two
of these values can share a colour.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace TernarySquareSieve

private def units : List ℕ := [1,2,4,5,7,8]

private def tag (j : ℕ) (v u : ℕ) : Fin 11 :=
  let i := 6*(v%2) + u%9 - (u%9)/3 - 1
  ⟨if i=j then 0 else if i<j then i%11 else (i-1)%11, by split_ifs <;> omega⟩

private def possible (j v : ℕ) (k : Fin 11) : List ℕ :=
  0 :: (units.filter fun u => tag j v u == k) ++
    ((units.filter fun u => tag j (v+1) u == k).map (3*·))

private def check (A B C j : ℕ) : Bool :=
  (List.range 2).all fun r => (List.range 11).all fun k =>
    let D := possible j r ⟨k%11, Nat.mod_lt _ (by decide)⟩
    D.all fun x => D.all fun y => D.all fun z =>
      (x%3==0 && y%3==0 && z%3==0) || (A*x+B*y+C*z)%9 != 0

private theorem avoids_of_check {a b c : ℤ} {j : ℕ}
    (hc : check (a : ZMod 9).val (b : ZMod 9).val (c : ZMod 9).val j = true) :
    AvoidsThree a b c 11 := by
  let v (n : ℕ) := n.factorization 3
  let u (n : ℕ) := n / 3^v n
  let col (n : ℕ) := tag j (v n) (u n)
  refine ⟨col,fun x y z hx hy hz hxy hyz eqn => ?_⟩
  let m := min (v x) (min (v y) (v z))
  have mx : m ≤ v x := by dsimp [m]; omega
  have my : m ≤ v y := by dsimp [m]; omega
  have mz : m ≤ v z := by dsimp [m]; omega
  have mm : m = v x ∨ m = v y ∨ m = v z := by dsimp [m]; omega
  let w (n : ℕ) := 3^(v n-m)*u n
  let t (n : ℕ) := if m=v n then u n % 9 else if v n=m+1 then 3*(u n%9) else 0
  have unit (n : ℕ) (hn : 0 < n) : u n % 3 ≠ 0 := fun h =>
    (Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn.ne' (Nat.dvd_of_mod_eq_zero h))
  have umem (n : ℕ) (hn : 0 < n) : u n % 9 ∈ units := by
    have h := unit n hn
    simp [units]
    omega
  have member (n : ℕ) (hn : 0<n) (k : Fin 11) (hk : col n=k) :
      t n ∈ possible j (m%2) k := by
    dsimp only [t]
    split_ifs with he he'
    · apply List.mem_cons_of_mem
      apply List.mem_append_left
      apply List.mem_filter.mpr
      refine ⟨umem n hn,beq_iff_eq.mpr ?_⟩
      simpa [col,tag,he] using hk
    · apply List.mem_cons_of_mem
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨u n%9,List.mem_filter.mpr ⟨umem n hn,beq_iff_eq.mpr ?_⟩,rfl⟩
      simpa [col,tag,he',Nat.add_mod] using hk
    · exact List.mem_cons_self
  have castTerm (n : ℕ) (hw : m ≤ v n) : (w n : ZMod 9) = t n := by
    have hu : ((u n % 9 : ℕ) : ZMod 9) = u n := by simp
    dsimp only [t,w]
    split_ifs with he he'
    · simp [he,hu]
    · rw [show v n - m=1 by omega]
      simp [hu]
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v n-m by omega)
      push_cast
      rw [hd,pow_add,show (3 : ZMod 9)^2=0 by decide]
      simp
  have strip (n : ℕ) (hw : m ≤ v n) : 3^m * w n = n := by
    dsimp [w]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hw]
    exact Nat.ordProj_mul_ordCompl_eq_self n 3
  have red : a*(w x)+b*(w y)+c*(w z)=0 := by
    have X := congrArg (fun n : ℕ => (n : ℤ)) (strip x mx)
    have Y := congrArg (fun n : ℕ => (n : ℤ)) (strip y my)
    have Z := congrArg (fun n : ℕ => (n : ℤ)) (strip z mz)
    push_cast at X Y Z
    rw [←X,←Y,←Z] at eqn
    apply (mul_eq_zero.mp ?_).resolve_left (show (3 : ℤ)^m ≠ 0 by positivity)
    linear_combination eqn
  have E : (a : ZMod 9)*(t x)+b*(t y)+c*(t z)=0 := by
    rw [←castTerm x mx,←castTerm y my,←castTerm z mz]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) red
  simp only [check,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne] at hc
  have H := hc (m%2) (by omega) (col y).val (col y).isLt
  rw [show (⟨(col y).val%11,Nat.mod_lt _ (by decide)⟩ : Fin 11)=col y from Fin.ext (Nat.mod_eq_of_lt (col y).isLt)] at H
  specialize H _ (member x hx _ hxy) _ (member y hy _ rfl) _ (member z hz _ hyz.symm)
  rcases H with ⟨⟨ux,uy⟩,uz⟩ | h
  · have nz (n : ℕ) (hn : 0<n) (hv : m=v n) : t n%3 ≠ 0 := by
      simpa [t,hv,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using unit n hn
    rcases mm with ex|ey|ez
    · exact nz x hx ex ux
    · exact nz y hy ey uy
    · exact nz z hz ez uz
  · apply h
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ 9).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val] using E

private def admissible (a b c : ZMod 9) : Prop :=
  IsUnit a ∧ IsUnit b ∧ IsUnit c ∧ a+b ≠ 0 ∧ a+c ≠ 0 ∧ b+c ≠ 0 ∧ a+b+c ≠ 0

private theorem merged : ∀ a b c : ZMod 9, admissible a b c →
    ∃ j : Fin 12, check a.val b.val c.val j = true := by
  unfold admissible
  decide +kernel

end TernarySquareSieve
open TernarySquareSieve

/-- Unit coefficients and nonvanishing subset sums modulo nine admit eleven colours. -/
theorem minColours_le_11_of_units_mod_nine (a : Fin 3 → ℤ)
    (hu : ∀ i, IsUnit (a i : ZMod 9))
    (h01 : (a 0 : ZMod 9)+a 1 ≠ 0) (h02 : (a 0 : ZMod 9)+a 2 ≠ 0)
    (h12 : (a 1 : ZMod 9)+a 2 ≠ 0) (ht : (a 0 : ZMod 9)+a 1+a 2 ≠ 0) :
    minColours a ≤ 11 := by
  obtain ⟨j,hj⟩ := merged (a 0) (a 1) (a 2) ⟨hu 0,hu 1,hu 2,h01,h02,h12,ht⟩
  exact minColours_le_of_avoids (avoidsColoring_of_avoidsThree (avoids_of_check hj))

end TruthMines.RadoBoundedness
