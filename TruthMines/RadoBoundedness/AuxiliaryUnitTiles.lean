import TruthMines.RadoBoundedness.CubicRatioColouring

/-!
# Multiplicative tiles for small auxiliary primes

A tile covers the nonzero residues by scalar multiples of one short list.
When the zero-padded list avoids the normalized coefficient equation, each
multiple can be assigned one colour of the first unit digit.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace TruthMines.RadoBoundedness

namespace AuxiliaryUnitTiles

private structure Tile where
  digits : List ℕ
  scales : List ℕ
  deriving DecidableEq

private def scale (p : ℕ) (T : Tile) {m : ℕ} (i : Fin m) : ZMod p := T.scales.getD i.val 1

private def Covers (p m : ℕ) (T : Tile) : Prop :=
  (∀ i : Fin m, scale p T i ≠ 0) ∧ ∀ x : ZMod p, x ≠ 0 →
    ∃ i : Fin m, ∃ u ∈ T.digits, x = scale p T i * u

private def Avoids {p : ℕ} (b c : ZMod p) (T : Tile) : Prop :=
  ∀ u ∈ 0::T.digits, ∀ v ∈ 0::T.digits, ∀ w ∈ 0::T.digits,
    (u : ZMod p) + b*v + c*w ≠ 0 ∨ (u = 0 ∧ v = 0 ∧ w = 0)

private def Good {p : ℕ} (b c : ZMod p) : Prop :=
  b*c*(1+b)*(1+c)*(b+c)*(1+b+c) ≠ 0

private def Certified (p m : ℕ) (tiles : List Tile) : Prop :=
  (∀ t ∈ tiles, Covers p m t) ∧ ∀ b c : ZMod p, Good b c → ∃ t ∈ tiles, Avoids b c t

/-- Five bits of a row at position `c` select a tile for the pair `b,c`. -/
private def witness (tiles : List Tile) (nonempty : 0 < tiles.length)
    (rows : List ℕ) (b c : ℕ) : Tile :=
  let index := (rows.getD b 0 >>> (5*c)) % 32
  tiles.get ⟨index % tiles.length, Nat.mod_lt _ nonempty⟩

private def rowSafe (p b c : ℕ) (T : Tile) : Bool :=
  let D := 0 :: T.digits
  let neg := D.map fun u => (p - u%p)%p
  T.digits.all (fun u => u%p != 0) &&
    D.all fun v => D.all fun w => (v==0 && w==0) || !neg.contains ((b*v+c*w)%p)

private def verifyRows (p : ℕ) (tiles : List Tile) (nonempty : 0 < tiles.length)
    (rows : List ℕ) : Bool :=
  (List.range p).all fun b => (List.range p).all fun c =>
    (b*c*(1+b)*(1+c)*(b+c)*(1+b+c))%p == 0 ||
      rowSafe p b c (witness tiles nonempty rows b c)

private theorem certified_from_rows {p m : ℕ} (hp : 0 < p)
    (tiles : List Tile) (nonempty : 0 < tiles.length) (rows : List ℕ)
    (hcov : ∀ t ∈ tiles, Covers p m t) (check : verifyRows p tiles nonempty rows = true) :
    Certified p m tiles := by
  let : NeZero p := ⟨hp.ne'⟩
  refine ⟨hcov, ?_⟩
  intro b c good
  have h : (b.val*c.val*(1+b.val)*(1+c.val)*(b.val+c.val)*(1+b.val+c.val)) % p ≠ 0 := by
    intro h0
    apply good
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h0)
    push_cast at hh
    simpa only [ZMod.natCast_zmod_val] using hh
  simp only [verifyRows,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at check
  have hs := (check b.val b.val_lt c.val c.val_lt).resolve_left h
  simp only [rowSafe,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,Bool.or_eq_true,
    beq_iff_eq,Bool.not_eq_true'] at hs
  refine ⟨witness tiles nonempty rows b.val c.val,List.get_mem _ _,?_⟩
  intro u hu v hv w hw
  by_cases eqn : (u : ZMod p) + b*v+c*w = 0
  · right
    rcases hs.2 v hv w hw with ⟨rfl,rfl⟩ | missing
    · simp at eqn
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp
      · exact (hs.1 _ hu' (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff u p).mp eqn))).elim
    · exfalso
      apply Bool.noConfusion ((List.contains_iff_mem.mpr ?_).symm.trans missing)
      apply List.mem_map.mpr
      refine ⟨u,hu,?_⟩
      have H : -(u : ZMod p) = ↑(b.val*v+c.val*w) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        linear_combination -eqn
      simpa only [ZMod.neg_val',ZMod.val_natCast] using congrArg ZMod.val H
  · exact Or.inl eqn

private theorem from_tiles {p m : ℕ} (hp : p.Prime) (hm : 0 < m) {tiles : List Tile}
    (cert : Certified p m tiles) {a b c : ℤ}
    (h : ¬(p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) : AvoidsThree a b c m := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b/A
  let C : ZMod p := c/A
  have prod : A*(b : ZMod p)*c*(A+b)*(A+c)*(b+c)*(A+b+c) ≠ 0 := by
    intro H
    apply h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact H
  have ha : A ≠ 0 := by intro H; simp [H] at prod
  have hb : B*A=b := div_mul_cancel₀ _ ha
  have hc : C*A=c := div_mul_cancel₀ _ ha
  have good : Good B C := by
    intro H
    apply prod
    rw [←hb,←hc]
    linear_combination A^7*H
  obtain ⟨T,ht,ok⟩ := cert.2 B C good
  obtain ⟨nz,cov⟩ := cert.1 T ht
  let f (x : ZMod p) : Fin m := if h : x=0 then ⟨0,hm⟩ else (cov x h).choose
  have member (i : Fin m) (x : ZMod p) (h : x=0 ∨ f x=i) :
      ∃ u ∈ 0::T.digits, x=scale p T i*u := by
    by_cases hx : x=0
    · exact ⟨0,by simp,by simp [hx]⟩
    · have hi := h.resolve_left hx
      have hx' := (cov x hx).choose_spec
      change ∃ u ∈ T.digits, x=scale p T (cov x hx).choose*u at hx'
      rw [show (cov x hx).choose=i by simpa [f,hx] using hi] at hx'
      obtain ⟨u,hu,hxu⟩ := hx'
      exact ⟨u,List.mem_cons_of_mem _ hu,hxu⟩
  apply avoidsThree_of_first_digit hp f
  intro i x y z hx hy hz hn eq
  obtain ⟨u,hu,rfl⟩ := member i x hx
  obtain ⟨v,hv,rfl⟩ := member i y hy
  obtain ⟨w,hw,rfl⟩ := member i z hz
  rcases ok u hu v hv w hw with hbad | ⟨rfl,rfl,rfl⟩
  · apply hbad
    change A*(_*_) + (b : ZMod p)*(_*_) + (c : ZMod p)*(_*_) = 0 at eq
    rw [←hb,←hc] at eq
    have H : (A*scale p T i)*((u : ZMod p)+B*v+C*w)=0 := by linear_combination eq
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero ha (nz i))
  · simp at hn

private theorem checked2 : Certified 2 1 [⟨[1], [1]⟩] := by
  unfold Certified Covers Avoids Good
  decide +kernel

private theorem checked3 : Certified 3 2 [⟨[1], [1,2]⟩] := by
  unfold Certified Covers Avoids Good
  decide +kernel

private theorem checked5 : Certified 5 4 [⟨[1], [1,2,3,4]⟩] := by
  unfold Certified Covers Avoids Good
  decide +kernel

private theorem checked7 : Certified 7 6 [⟨[1], [1,2,3,4,5,6]⟩] := by
  unfold Certified Covers Avoids Good
  decide +kernel

private theorem checked11 : Certified 11 10 [⟨[1], [1,2,3,4,5,6,7,8,9,10]⟩] := by
  unfold Certified Covers Avoids Good
  decide +kernel

private def tiles13 : List Tile := [
  ⟨[1, 12], [1, 2, 3, 4, 5, 6]⟩,
  ⟨[1, 6], [1, 10, 9, 12, 3, 4]⟩,
  ⟨[1, 2], [1, 4, 3, 12, 9, 10]⟩,
  ⟨[1, 5], [1, 12, 2, 11, 4, 9]⟩]

private theorem checked13 : Certified 13 6 tiles13 := by
  unfold Certified Covers Avoids Good
  decide +kernel

private def tiles17 : List Tile := [
  ⟨[1, 16], [1, 2, 3, 4, 5, 6, 7, 8]⟩,
  ⟨[1, 8], [1, 13, 16, 4, 3, 5, 14, 12]⟩,
  ⟨[1, 2], [1, 4, 16, 13, 3, 12, 14, 5]⟩,
  ⟨[1, 3], [1, 9, 13, 15, 16, 8, 4, 2]⟩]

private theorem checked17 : Certified 17 8 tiles17 := by
  unfold Certified Covers Avoids Good
  decide +kernel

private def tiles19 : List Tile := [
  ⟨[1, 18], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
  ⟨[1, 2], [1, 4, 16, 7, 9, 17, 11, 6, 5]⟩,
  ⟨[1, 14], [1, 6, 17, 7, 4, 5, 11, 9, 16]⟩,
  ⟨[1, 4, 16], [1, 7, 11, 2, 14, 3]⟩,
  ⟨[1, 3], [1, 9, 5, 7, 6, 16, 11, 4, 17]⟩]

private theorem checked19 : Certified 19 9 tiles19 := by
  unfold Certified Covers Avoids Good
  decide +kernel

private def tiles23 : List Tile := [
  ⟨[1, 22], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨[1, 11], [1, 6, 13, 9, 8, 2, 12, 3, 18, 16, 4]⟩,
  ⟨[1, 5], [1, 2, 4, 8, 16, 9, 18, 13, 3, 6, 12]⟩,
  ⟨[1, 9, 12], [1, 16, 3, 2, 5, 11, 15, 10]⟩]

private theorem checked23 : Certified 23 11 tiles23 := by
  unfold Certified Covers Avoids Good
  decide +kernel

private def tiles29 : List Tile := [
  ⟨[1, 4, 16], [1, 6, 7, 13, 20, 2, 12, 14, 26, 11]⟩,
  ⟨[1, 18, 5], [1, 3, 9, 27, 23, 11, 4, 12, 7, 21]⟩,
  ⟨[1, 19, 13], [1, 15, 22, 11, 20, 10, 5, 17, 23, 26]⟩,
  ⟨[1, 12, 28, 17], [1, 2, 4, 8, 16, 3, 6]⟩,
  ⟨[1, 3, 9], [1, 27, 4, 21, 16, 26, 6, 17, 24, 10]⟩,
  ⟨[1, 8, 6], [1, 19, 13, 15, 24, 21, 22, 12, 25, 11]⟩,
  ⟨[1, 14, 22], [1, 18, 5, 3, 25, 15, 9, 17, 16, 27]⟩,
  ⟨[1, 16, 24, 7], [1, 25, 2, 21, 4, 13, 8, 26]⟩,
  ⟨[1, 2, 4], [1, 8, 6, 19, 7, 27, 13, 17, 20, 15]⟩,
  ⟨[1, 9, 23], [1, 4, 16, 6, 24, 2, 8, 3, 12, 19]⟩,
  ⟨[1, 2, 28, 27], [1, 16, 24, 7, 25, 23, 20]⟩,
  ⟨[1, 3, 28, 26], [1, 16, 24, 7, 25, 23, 20]⟩,
  ⟨[1, 18, 26], [1, 2, 4, 8, 16, 3, 6, 12, 24, 19, 9]⟩]

private def rows29 : List ℕ := [
  0, 1406323260106504186722590238918800605184, 85571730778163445960734556648342814720, 43561835196247114854258118428162844000288,
  46278486324321534406066361154446899150848, 170148973173409032058731957075579110400, 50510665231278660956969718173708484768, 220555104426577250052475763636782445397056,
  133603494119755008589643649168313939918912, 132117414664885059532383645847641389206560, 405659116827883081312658410800614637507584, 91280911201814901804497935459395915746304,
  2810073706693501989140733738129789288480, 134840961372310501706795067487146280584224, 43695713247999682686761999984105094130720, 103530993256933153943398792695665349623808,
  47686346541385603279958498644908873646240, 2764794555831683502534113074874853394432, 134925950063710264510778445377360696970272, 1462275410530191834819162906962897666048,
  130970289572221860027537583863908020847616, 130714954514206403651063387297804216043552, 44069474284903314567114260107886383368192, 137001352682673276963514193677908226048,
  87410326493565070875229286980049040441408, 481934346989287367036760789214658335606816, 85070591773643968731034187413770469408, 44026691099963322704514409197647787229184,
  0]

private theorem checked29 : Certified 29 11 tiles29 := by
  apply certified_from_rows (by decide) tiles29 (by decide) rows29
  · unfold Covers
    decide +kernel
  · decide +kernel

private def tiles31 : List Tile := [
  ⟨[1, 25, 5], [1, 3, 9, 27, 19, 26, 16, 17, 20, 29]⟩,
  ⟨[1, 9, 19], [1, 16, 8, 4, 2, 3, 17, 24, 12, 6]⟩,
  ⟨[1, 13, 14], [1, 27, 16, 29, 8, 30, 4, 15, 2, 23]⟩,
  ⟨[1, 17, 10], [1, 15, 8, 27, 2, 30, 16, 23, 4, 29]⟩,
  ⟨[1, 3, 9], [1, 27, 16, 29, 8, 30, 4, 15, 2, 23]⟩,
  ⟨[1, 19, 20], [1, 8, 2, 16, 4, 3, 24, 6, 17, 12]⟩,
  ⟨[1, 16, 8, 4, 2], [1, 3, 9, 27, 19, 26]⟩,
  ⟨[1, 26, 25], [1, 30, 3, 28, 9, 22, 27, 4, 19, 12]⟩,
  ⟨[1, 20, 28], [1, 2, 4, 8, 16, 3, 6, 12, 24, 17]⟩,
  ⟨[1, 3, 13], [1, 27, 16, 29, 8, 30, 4, 15, 2, 23]⟩]

private def rows31 : List ℕ := [
  0, 2764794312362263430248906224185664077856, 54449166439509473277250560049536847314944, 6808519976657151219011460442137491996672,
  8019502617081398801065021470339501056, 89202980794163057385350186807734883095412768, 90641694685645771832620362320872949737885824, 49000663432803298144275682120913442046976,
  48784241251334552794630293790965136969695232, 135199628978636337679862859904358810841513984, 46085128162976520629424790621356480909017088, 1361129467683753967411656073490354704384,
  2790400479343425638644676270132354049116224, 2877430440110419607083442689734993965776896, 320575934535882387165878157662157921528578048, 2832519772278463528965800287424951913316352,
  44602851526691228927836059152750402536082432, 4083388404318912199567656695576242814976, 133809915709257337574862014856640924481520640, 180018903995338313789635470570470565085184000,
  44920023052864338768985022048359539546112, 6974810210074545067860088208181674597418048, 8166776814976077444069030545811027689472, 1361129470219055093343267763059709607936,
  6805647341072912978021663104513597312000, 44602894062189878527098955339026438792675360, 138078466950636961758859331232476839566024768, 2722258936833228752073608196021955855360,
  44605573785667161254833488384428080246030336, 1397922498607242496577812156163850372120576, 0]

private theorem checked31 : Certified 31 11 tiles31 := by
  apply certified_from_rows (by decide) tiles31 (by decide) rows31
  · unfold Covers
    decide +kernel
  · decide +kernel

private def tiles37 : List Tile := [
  ⟨[1, 31, 36, 6], [1, 2, 4, 8, 16, 32, 27, 17, 34]⟩,
  ⟨[1, 2, 4, 8], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩,
  ⟨[1, 17, 30, 29], [1, 12, 33, 26, 16, 7, 10, 9, 34]⟩,
  ⟨[1, 15, 3, 8], [1, 9, 7, 26, 12, 34, 10, 16, 33]⟩,
  ⟨[1, 4, 16, 27], [1, 34, 9, 10, 7, 2, 31, 18, 20, 14]⟩,
  ⟨[1, 32, 25, 23], [1, 33, 16, 10, 34, 12, 26, 7, 9]⟩,
  ⟨[1, 23, 11, 31], [1, 10, 26, 2, 20, 15, 4, 3, 30]⟩,
  ⟨[1, 34, 9, 10, 7], [1, 16, 2, 32, 4, 27, 8, 17]⟩,
  ⟨[1, 30, 12, 27], [1, 33, 16, 10, 34, 2, 29, 32, 20, 31]⟩,
  ⟨[1, 9, 7, 26, 12], [1, 34, 2, 31, 4, 25, 8, 13]⟩,
  ⟨[1, 8, 27, 31], [1, 26, 10, 2, 15, 20, 4, 30, 3]⟩,
  ⟨[1, 27, 26, 36, 10, 11], [1, 2, 4, 8, 16, 32]⟩,
  ⟨[1, 25, 33, 11], [1, 16, 34, 26, 9, 2, 32, 31, 15, 18]⟩,
  ⟨[1, 13, 21, 14], [1, 34, 9, 10, 7, 16, 26, 33, 12]⟩,
  ⟨[1, 20, 36, 17], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩,
  ⟨[1, 2, 30, 5], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩,
  ⟨[1, 2, 27, 17], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩,
  ⟨[1, 32, 30, 35], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩,
  ⟨[1, 2, 4, 13], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩,
  ⟨[1, 2, 30, 17], [1, 16, 34, 26, 9, 33, 10, 12, 7]⟩]

private def rows37 : List ℕ := [
  0, 3281164175666213410604696331297417716794807495459872, 140715293723736855299270247243067520434206783079456, 95781153993216793064600403728471732769521286598689824,
  146664750752631273180445203736535604478229769666237504, 374147362867330176767543354406718452607277476085792, 194651557249452973568772548017378648109658197818704928, 254438300678181535967006576561375071230949434851456,
  670482286193977531607860242936014152183730584875448416, 16462583560758265913861622810972281355137404098510912, 140533166323805245346198434321462618321054620188704, 143673104093442390059842156523509378119710128029565984,
  112757957278687847632498248722288821612402956982879264, 288981321473991873559952834479562753570885403162318880, 701566790415216653620858145620522580211079128809600, 319706357872193848477117336742214013342437081120,
  639412672187166008584230983682950736357523193952, 1496623575786770412638982139339235425691753351610432, 150312611744242599037213979963380028415342764215145536, 157234329173355598739719124123576565341318054974362656,
  8979603255474077781927441226207037729602688197525536, 91363496153869376714548455234652671210822828096, 639420947854874799374861711928219540466945753152, 327467989557545721733209646788555093264575550718016,
  200776808911741891483465421064273785333003022375584800, 193339174806399082122950615305136687560863806684073024, 95782590027448513964647767712060006553497871121908768, 93582047156798678903666087239702356367969068515456,
  2993384384782944997053700119701633956707621385830528, 383134551148858388823442258042372976578310494260037792, 160860136698517123083293469220989253343734555213856, 241324660792567654033894266301710264379357517950624832,
  798045859588332705618144120087504354350683949891744, 262019844699561391356699665102638853113327837864004800, 193760086745495595534976049387618611637627725597900864, 102001350989044030314373445107928472116334757785174016,
  0]

private theorem checked37 : Certified 37 11 tiles37 := by
  apply certified_from_rows (by decide) tiles37 (by decide) rows37
  · unfold Covers
    decide +kernel
  · decide +kernel

private def tiles41 : List Tile := [
  ⟨[1, 32, 40, 9], [1, 6, 36, 11, 25, 27, 39, 29, 10, 19]⟩,
  ⟨[1, 10, 18, 16, 37], [1, 6, 36, 11, 25, 27, 39, 29]⟩,
  ⟨[1, 36, 25, 39], [1, 10, 18, 16, 37, 6, 19, 26, 14, 17]⟩,
  ⟨[1, 39, 4, 33], [1, 16, 10, 37, 18, 6, 14, 19, 17, 26]⟩,
  ⟨[1, 29, 21, 35], [1, 31, 18, 25, 37, 40, 10, 23, 16, 4]⟩,
  ⟨[1, 21, 31, 36], [1, 18, 37, 10, 16, 6, 26, 17, 19, 14]⟩,
  ⟨[1, 19, 33, 12], [1, 23, 37, 31, 16, 40, 18, 4, 10, 25]⟩,
  ⟨[1, 27, 32, 3], [1, 40, 6, 35, 36, 5, 11, 30, 25, 16]⟩,
  ⟨[1, 11, 39, 19], [1, 4, 16, 23, 10, 40, 37, 25, 18, 31]⟩,
  ⟨[1, 33, 23, 21], [1, 37, 16, 18, 10, 6, 17, 14, 26, 19]⟩,
  ⟨[1, 6, 36, 11], [1, 25, 10, 4, 18, 40, 16, 31, 37, 23]⟩,
  ⟨[1, 4, 16, 23, 10], [1, 40, 6, 35, 36, 5, 11, 30]⟩,
  ⟨[1, 24, 2, 7], [1, 4, 16, 23, 10, 40, 37, 25, 18, 31]⟩,
  ⟨[1, 26, 20, 28], [1, 31, 18, 25, 37, 40, 10, 23, 16, 4]⟩,
  ⟨[1, 27, 21, 34], [1, 25, 10, 4, 18, 40, 16, 31, 37, 23]⟩,
  ⟨[1, 6, 36, 34], [1, 25, 10, 4, 18, 40, 16, 31, 37, 23]⟩,
  ⟨[1, 6, 39, 11], [1, 25, 10, 4, 18, 40, 16, 31, 37, 23]⟩]

private def rows41 : List ℕ := [
  0, 1619945112568068333202657323109813621819526471984028386336, 6006791710941266724592844306556079935727295562879008, 50220022548555184817702437441681874087260903395056695684160,
  20400963766814939416106300418809421445185290344879580315776, 1863514583538928925552365463633831617642428531011088318656, 3189123222003465269206568658821217974877269320244307984416, 50217101230620225795393979407742226730957967122904500933792,
  1496670447726873140579284083194787588167623570882688, 51985411435715607488087761569869176616857002901125778673728, 1544807230658767048189622949314567985128344033165344, 50216814029334953715464760604892917136472391828955975390240,
  3138598766957993058755174096996445185939291026644231356448, 3538687850860754443299935266835458874423340824129130496096, 153839756433226422852993668159866533471413808122015893193760, 1569323325801139969095839687955678725384540816516201939040,
  1498043772219047522398265281238750645905912070406176, 803469022177954523292614946694174558087182358916124223996960, 152219718581176177651714742972398887552116195175922187568160, 100433774479394138062462828588462950985909171994172550284320,
  4494120478492382745399974302658220980516928454918176, 1509732663218988266506773289008141992235113199435904, 100433677201571120185378833842298393805411079626476329370688, 757960043533256623126069846223573620449306782910757101249696,
  100433627814562739144603737687665802133579455308980365034560, 6008241883766222170588520737306047786354452895629408, 4708113645916899770397463236080779920279941104037703745568, 102102563302137178745491669576109085108752765169468720612416,
  4759985041341006973608372969836323004027790087729550786592, 7846568735561941702956182594749366173393887877807355232320, 50216814041530829833397012614014613826146116789186714417216, 4690159996119542995139306736601465382327553491992640,
  153844215020623172390439023062877624970155511499009770469408, 9269030353400332118518297496865128074826355365117984, 50216865051864292056784848152340522252527675777158800740384, 1767016747143380028370573202750640468317438439212508610624,
  6332319471189514202236418069552431341381543181219786719264, 1620039350099355877631831359204148422531273823885056802848, 53410582483666841061675106139775025876195775727952131522592, 51786090817903725175290835756135460299729062234791958577152,
  0]

private theorem checked41 : Certified 41 11 tiles41 := by
  apply certified_from_rows (by decide) tiles41 (by decide) rows41
  · unfold Covers
    decide +kernel
  · decide +kernel

end AuxiliaryUnitTiles

open AuxiliaryUnitTiles

/-- If any one of these five primes misses every nonempty subset sum, eleven colours suffice. -/
theorem avoidsThree_eleven_of_auxiliary_prime {p : ℕ} {a b c : ℤ}
    (hp : p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23)
    (h : ¬ (p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) : AvoidsThree a b c 11 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact avoidsThree_mono (by decide : 10 ≤ 11) (from_tiles (by decide) (by decide) checked11 h)
  · exact avoidsThree_mono (by decide : 6 ≤ 11) (from_tiles (by decide) (by decide) checked13 h)
  · exact avoidsThree_mono (by decide : 8 ≤ 11) (from_tiles (by decide) (by decide) checked17 h)
  · exact avoidsThree_mono (by decide : 9 ≤ 11) (from_tiles (by decide) (by decide) checked19 h)
  · exact from_tiles (by decide) (by decide) checked23 h

/-- Every prime through forty-one divides a nonempty subset sum of any eleven-colour obstruction. -/
theorem dvd_subset_sum_product_of_prime_le_forty_one {p : ℕ} (hp : p.Prime) (hsmall : p≤41)
    {a b c : ℤ} (hno : ¬AvoidsThree a b c 11) : (p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c) := by
  by_contra h
  apply hno
  have H : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 := by
    have classify : ∀ q : Fin 42, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 ∨ q.val=7 ∨ q.val=11 ∨ q.val=13 ∨ q.val=17 ∨ q.val=19 ∨ q.val=23 ∨ q.val=29 ∨ q.val=31 ∨ q.val=37 ∨ q.val=41 := by decide
    exact classify ⟨p,by omega⟩ hp
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidsThree_mono (by decide : 1 ≤ 11) (from_tiles (by decide) (by decide) checked2 h)
  · exact avoidsThree_mono (by decide : 2 ≤ 11) (from_tiles (by decide) (by decide) checked3 h)
  · exact avoidsThree_mono (by decide : 4 ≤ 11) (from_tiles (by decide) (by decide) checked5 h)
  · exact avoidsThree_mono (by decide : 6 ≤ 11) (from_tiles (by decide) (by decide) checked7 h)
  · exact avoidsThree_mono (by decide : 10 ≤ 11) (from_tiles (by decide) (by decide) checked11 h)
  · exact avoidsThree_mono (by decide : 6 ≤ 11) (from_tiles (by decide) (by decide) checked13 h)
  · exact avoidsThree_mono (by decide : 8 ≤ 11) (from_tiles (by decide) (by decide) checked17 h)
  · exact avoidsThree_mono (by decide : 9 ≤ 11) (from_tiles (by decide) (by decide) checked19 h)
  · exact from_tiles (by decide) (by decide) checked23 h
  · exact from_tiles (by decide) (by decide) checked29 h
  · exact from_tiles (by decide) (by decide) checked31 h
  · exact from_tiles (by decide) (by decide) checked37 h
  · exact from_tiles (by decide) (by decide) checked41 h

/-- An auxiliary prime 13 avoiding the seven subset sums gives 6 colours. -/
theorem minColours_le_of_auxiliary_13 (a : Fin 3 → ℤ)
    (h : ¬ (13 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 6 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 13) (by decide) checked13 h))

/-- An auxiliary prime 17 avoiding the seven subset sums gives 8 colours. -/
theorem minColours_le_of_auxiliary_17 (a : Fin 3 → ℤ)
    (h : ¬ (17 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 8 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 17) (by decide) checked17 h))

/-- An auxiliary prime 19 avoiding the seven subset sums gives 9 colours. -/
theorem minColours_le_of_auxiliary_19 (a : Fin 3 → ℤ)
    (h : ¬ (19 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 9 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 19) (by decide) checked19 h))

/-- An auxiliary prime 23 avoiding the seven subset sums gives 11 colours. -/
theorem minColours_le_of_auxiliary_23 (a : Fin 3 → ℤ)
    (h : ¬ (23 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 23) (by decide) checked23 h))

/-- An auxiliary prime 29 avoiding the seven subset sums gives eleven colours. -/
theorem minColours_le_of_auxiliary_29 (a : Fin 3 → ℤ)
    (h : ¬ (29 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 29) (by decide) checked29 h))

/-- An auxiliary prime 31 avoiding the seven subset sums gives eleven colours. -/
theorem minColours_le_of_auxiliary_31 (a : Fin 3 → ℤ)
    (h : ¬ (31 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 31) (by decide) checked31 h))

/-- An auxiliary prime 37 avoiding the seven subset sums gives eleven colours. -/
theorem minColours_le_of_auxiliary_37 (a : Fin 3 → ℤ)
    (h : ¬ (37 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 37) (by decide) checked37 h))

/-- An auxiliary prime 41 avoiding the seven subset sums gives eleven colours. -/
theorem minColours_le_of_auxiliary_41 (a : Fin 3 → ℤ)
    (h : ¬ (41 : ℤ) ∣ a 0*a 1*a 2*(a 0+a 1)*(a 0+a 2)*(a 1+a 2)*(a 0+a 1+a 2)) :
    minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (from_tiles (by decide : Nat.Prime 41) (by decide) checked41 h))

end TruthMines.RadoBoundedness
