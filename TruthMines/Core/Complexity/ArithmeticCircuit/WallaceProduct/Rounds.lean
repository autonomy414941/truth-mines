module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Initial
public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.RowCount

/-!
# Independent carry-save rounds on the actual gate array

Each triple uses inputs from before the round. Appending the gates
for another triple is not a dependency on that triple's outputs.
The work is charged only for the triples actually removed, and
the total value remains the original full unsigned product.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct
open BinaryAddition Brent

variable {n m w t : ℕ} {D : ADag n m}

theorem oneRound (hw : 0<w) (z : Signal D (zeroMeaning n) t) (xs : List (Row D w t))
    (fits : ∀ x y, total xs x y<2^w) :
    ∃ (E : Expansion D (5*w*(xs.length/3)) (t+3)) (ys : List (Row E.dag w (t+3))),
      ys.length=nextCount xs.length ∧ ∀ x y, total ys x y=total xs x y := by
  generalize hk : xs.length=k
  revert xs
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro xs fits he
    subst k
    by_cases short : xs.length<3
    · let E := (Expansion.ident D).relax (w':=5*w*(xs.length/3)) (Nat.zero_le _)
        (t':=t+3) (Nat.zero_le _)
      let ys := xs.map (fun a => a.later (show t≤t+3 by omega))
      have hl : ys.length=xs.length := List.length_map _
      have q : xs.length/3=0 := Nat.div_eq_of_lt short
      have hl' : ys.length=nextCount xs.length := by rw [hl,nextCount,q,Nat.sub_zero]
      exact ⟨E,ys,hl',fun x y => total_later xs (by omega) x y⟩
    · rcases xs with _ | ⟨A, _ | ⟨B, _ | ⟨C, tail⟩⟩⟩
      · simp at short
      · simp at short
      · simp at short
      · have ht (x y) : total tail x y<2^w := by
          have v := fits x y
          simp only [total_cons] at v
          omega
        obtain ⟨P,rs,hlen,hvals⟩ := ih tail.length (by simp only [List.length_cons]; omega) tail ht rfl
        obtain ⟨F,L,H,hc⟩ := compressRows hw (z.keep P.toBuilder)
          (A.keep P.toBuilder) (B.keep P.toBuilder) (C.keep P.toBuilder)
        have q : ((A::B::C::tail).length/3)=tail.length/3+1 := by
          simp only [List.length_cons]
          omega
        let E := (P.follow F).relax (w':=5*w*((A::B::C::tail).length/3))
          (by rw [q,Nat.mul_add,Nat.mul_one]) (t':=t+3) (by omega)
        let out : List (Row F.dag w (t+3)) := L::H::rs.map (fun a => a.keep F.toBuilder)
        have outLen : out.length=nextCount (A::B::C::tail).length := by
          change (rs.map (fun a => a.keep F.toBuilder)).length+1+1 = nextCount (A::B::C::tail).length
          calc
            _ = rs.length+1+1 := by rw [List.length_map]
            _ = nextCount (A::B::C::tail).length := by
              rw [hlen]
              simp only [nextCount,List.length_cons]
              omega
        have amount (x y) : total out x y=total (A::B::C::tail) x y := by
          have trip : A.value x y+B.value x y+C.value x y<2^w := by
            have hh := fits x y
            change A.value x y+(B.value x y+(C.value x y+total tail x y))<2^w at hh
            omega
          have ar := hc x y trip
          change L.value x y+H.value x y=A.value x y+B.value x y+C.value x y at ar
          change L.value x y+(H.value x y+total (rs.map (fun a => a.keep F.toBuilder)) x y) =
            A.value x y+(B.value x y+(C.value x y+total tail x y))
          rw [total_keep,hvals]
          omega
        exact ⟨E,out,outLen,amount⟩

private theorem count_two (m a b : ℕ) (ha : a≤m) (hb : b=nextCount a) :
    m-a+a/3+b/3=m-nextCount (nextCount a) := by
  unfold nextCount at hb ⊢
  omega

/-- Two rounds are grouped for the logarithmic accounting. The size
reservation telescopes with the number of rows actually eliminated. -/
theorem rounds (hw : 0<w) (z : Signal D (zeroMeaning n) t) (xs : List (Row D w t))
    (fits : ∀ x y, total xs x y<2^w) (d : ℕ) :
    ∃ (E : Expansion D (5*w*(xs.length-afterPairs d xs.length)) (t+6*d))
      (ys : List (Row E.dag w (t+6*d))),
      ys.length=afterPairs d xs.length ∧ ∀ x y, total ys x y=total xs x y := by
  induction d with
  | zero =>
    let E := (Expansion.ident D).relax (w':=5*w*(xs.length-afterPairs 0 xs.length))
      (Nat.zero_le _) (t':=t+6*0) (Nat.zero_le _)
    exact ⟨E,xs, rfl,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨P,ys,hy,hys⟩ := ih
    let pz := (z.keep P.toBuilder).later (by omega : t≤t+6*d)
    obtain ⟨Q,zs,hz,hzs⟩ := oneRound hw pz ys (by intro x y; rw [hys]; exact fits x y)
    let qz := (pz.keep Q.toBuilder).later (by omega : t+6*d≤(t+6*d)+3)
    obtain ⟨F,vs,hv,hvs⟩ := oneRound hw qz zs (by intro x y; rw [hzs,hys]; exact fits x y)
    have hmax : ys.length≤xs.length := hy.trans_le (afterPairs_le _ _)
    have qty : xs.length-afterPairs d xs.length+ys.length/3+zs.length/3 =
        xs.length-afterPairs (d+1) xs.length := calc
      _ = xs.length-ys.length+ys.length/3+zs.length/3 :=
        congrArg (fun i => xs.length-i+ys.length/3+zs.length/3) hy.symm
      _ = xs.length-nextCount (nextCount ys.length) := count_two _ _ _ hmax hz
      _ = _ := congrArg (fun i => xs.length-nextCount (nextCount i)) hy
    let E := ((P.follow Q).follow F).relax (w':=5*w*(xs.length-afterPairs (d+1) xs.length))
      (by rw [← Nat.mul_add,← Nat.mul_add,qty]) (t':=t+6*(d+1)) (by omega)
    have len : vs.length=afterPairs (d+1) xs.length :=
      hv.trans (congrArg nextCount (hz.trans (congrArg nextCount hy)))
    exact ⟨E,vs,len,fun x y => (hvs x y).trans ((hzs x y).trans (hys x y))⟩

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
