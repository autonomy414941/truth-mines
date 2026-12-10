module

public import TruthMines.MultipartiteQuadrilateralRamsey.Foundations

/-!
# Explicit Quadrilateral-Free Multipartite Edge-Coloring Witnesses

This module provides 14 explicit symmetric `k`-edge-coloring matrices of balanced complete
multipartite graphs `K_n^p`, each certified quadrilateral-free inside Lean's kernel via
`not_multipartiteQuadrilateralRamseyUpper_of_validMatrix` and pure `decide` evaluation.

Each `(p * n) × (p * n)` matrix stores row `a` as a base-`8` bit-packed natural number
(3 bits per entry) dispatched by a balanced binary comparison tree of depth `≤ 5`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

/-- Extract a `Fin k` color (`0 < k ≤ 8`) from a 3-bit-per-column packed row integer. -/
def unpackColor {k : ℕ} (hk : 0 < k) (rowBits colIdx : ℕ) : Fin k :=
  ⟨((rowBits >>> (3 * colIdx)) &&& 7) % k, Nat.mod_lt _ hk⟩

private def witnessMatrix_two_two_four (a b : Fin (2 * 4)) : Fin 2 :=
  let rowBits : ℕ :=
    if a.1 ≤ 3 then
      if a.1 ≤ 1 then
        if a.1 ≤ 0 then
          2134016
        else
          294912
      else
        if a.1 ≤ 2 then
          2359296
        else
          4096
    else
      if a.1 ≤ 5 then
        if a.1 ≤ 4 then
          513
        else
          9
      else
        if a.1 ≤ 6 then
          72
        else
          65
  unpackColor (by decide : 0 < 2) rowBits b.1

/-- Explicit `2`-coloring of `K_{4}^{2}` with no monochromatic quadrilateral (`r_{2}(C_4, 2) ≥ 5`). -/
theorem not_upper_two_two_four : ¬ MultipartiteQuadrilateralRamseyUpper 2 2 4 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_two_two_four (by decide)

private def witnessMatrix_three_two_two (a b : Fin (3 * 2)) : Fin 2 :=
  let rowBits : ℕ :=
    if a.1 ≤ 2 then
      if a.1 ≤ 1 then
        if a.1 ≤ 0 then
          32832
        else
          512
      else
        4097
    else
      if a.1 ≤ 4 then
        if a.1 ≤ 3 then
          36872
        else
          576
      else
        513
  unpackColor (by decide : 0 < 2) rowBits b.1

/-- Explicit `2`-coloring of `K_{2}^{3}` with no monochromatic quadrilateral (`r_{3}(C_4, 2) ≥ 3`). -/
theorem not_upper_three_two_two : ¬ MultipartiteQuadrilateralRamseyUpper 3 2 2 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_three_two_two (by decide)

private def witnessMatrix_two_three_ten (a b : Fin (2 * 10)) : Fin 3 :=
  let rowBits : ℕ :=
    if a.1 ≤ 9 then
      if a.1 ≤ 4 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              18652203300421632
            else
              162139072020611072
          else
            288556398529216512
        else
          if a.1 ≤ 3 then
            38642404877664256
          else
            5075973812781056
      else
        if a.1 ≤ 7 then
          if a.1 ≤ 6 then
            if a.1 ≤ 5 then
              309060769968816128
            else
              329048656558686208
          else
            148970769936809984
        else
          if a.1 ≤ 8 then
            22554300274180096
          else
            182435521945927680
    else
      if a.1 ≤ 14 then
        if a.1 ≤ 12 then
          if a.1 ≤ 11 then
            if a.1 ≤ 10 then
              19402770
            else
              302289026
          else
            272699921
        else
          if a.1 ≤ 13 then
            33625160
          else
            134489233
      else
        if a.1 ≤ 17 then
          if a.1 ≤ 16 then
            if a.1 ≤ 15 then
              155190338
            else
              2433602
          else
            172532224
        else
          if a.1 ≤ 18 then
            285770761
          else
            136904840
  unpackColor (by decide : 0 < 3) rowBits b.1

/-- Explicit `3`-coloring of `K_{10}^{2}` with no monochromatic quadrilateral (`r_{2}(C_4, 3) ≥ 11`). -/
theorem not_upper_two_three_ten : ¬ MultipartiteQuadrilateralRamseyUpper 2 3 10 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_two_three_ten (by decide)

private def witnessMatrix_three_three_six (a b : Fin (3 * 6)) : Fin 3 :=
  let rowBits : ℕ :=
    if a.1 ≤ 8 then
      if a.1 ≤ 4 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              4578443899437056
            else
              290958434893824
          else
            75473329848320
        else
          if a.1 ≤ 3 then
            2543180331352064
          else
            2851035817705472
      else
        if a.1 ≤ 6 then
          if a.1 ≤ 5 then
            5101821194665984
          else
            2331514406740048
        else
          if a.1 ≤ 7 then
            4786242835190794
          else
            602669810978898
    else
      if a.1 ≤ 13 then
        if a.1 ≤ 11 then
          if a.1 ≤ 10 then
            if a.1 ≤ 9 then
              2889516557861897
            else
              317896299422336
          else
            4513014195749505
        else
          if a.1 ≤ 12 then
            10773102737
          else
            10741883976
      else
        if a.1 ≤ 15 then
          if a.1 ≤ 14 then
            17331389521
          else
            1359515778
        else
          if a.1 ≤ 16 then
            1377903112
          else
            17318613506
  unpackColor (by decide : 0 < 3) rowBits b.1

/-- Explicit `3`-coloring of `K_{6}^{3}` with no monochromatic quadrilateral (`r_{3}(C_4, 3) ≥ 7`). -/
theorem not_upper_three_three_six : ¬ MultipartiteQuadrilateralRamseyUpper 3 3 6 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_three_three_six (by decide)

private def witnessMatrix_five_three_three (a b : Fin (5 * 3)) : Fin 3 :=
  let rowBits : ℕ :=
    if a.1 ≤ 7 then
      if a.1 ≤ 3 then
        if a.1 ≤ 1 then
          if a.1 ≤ 0 then
            4552804013056
          else
            1169608999424
        else
          if a.1 ≤ 2 then
            9356603596800
          else
            1185562492938
      else
        if a.1 ≤ 5 then
          if a.1 ≤ 4 then
            9347195469953
          else
            4546258534480
        else
          if a.1 ≤ 6 then
            1178968528001
          else
            4536827682826
    else
      if a.1 ≤ 11 then
        if a.1 ≤ 9 then
          if a.1 ≤ 8 then
            9363162989136
          else
            5497579119121
        else
          if a.1 ≤ 10 then
            687197458568
          else
            8864846349378
      else
        if a.1 ≤ 13 then
          if a.1 ≤ 12 then
            10741940746
          else
            1359483984
        else
          17349779585
  unpackColor (by decide : 0 < 3) rowBits b.1

/-- Explicit `3`-coloring of `K_{3}^{5}` with no monochromatic quadrilateral (`r_{5}(C_4, 3) ≥ 4`). -/
theorem not_upper_five_three_three : ¬ MultipartiteQuadrilateralRamseyUpper 5 3 3 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_five_three_three (by decide)

private def witnessMatrix_six_three_two (a b : Fin (6 * 2)) : Fin 3 :=
  let rowBits : ℕ :=
    if a.1 ≤ 5 then
      if a.1 ≤ 2 then
        if a.1 ≤ 1 then
          if a.1 ≤ 0 then
            17467183744
          else
            8861033536
        else
          17215848458
      else
        if a.1 ≤ 4 then
          if a.1 ≤ 3 then
            9949151249
          else
            19464192017
        else
          8758231176
    else
      if a.1 ≤ 8 then
        if a.1 ≤ 7 then
          if a.1 ≤ 6 then
            1208033872
          else
            2449477705
        else
          2151744129
      else
        if a.1 ≤ 10 then
          if a.1 ≤ 9 then
            4494354
          else
            38019584
        else
          41610
  unpackColor (by decide : 0 < 3) rowBits b.1

/-- Explicit `3`-coloring of `K_{2}^{6}` with no monochromatic quadrilateral (`r_{6}(C_4, 3) ≥ 3`). -/
theorem not_upper_six_three_two : ¬ MultipartiteQuadrilateralRamseyUpper 6 3 2 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_six_three_two (by decide)

private def witnessMatrix_three_four_ten (a b : Fin (3 * 10)) : Fin 4 :=
  let rowBits : ℕ :=
    if a.1 ≤ 14 then
      if a.1 ≤ 7 then
        if a.1 ≤ 3 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              367636913711865742942535680
            else
              465215229971314258953109504
          else
            if a.1 ≤ 2 then
              7977277472291338556801024
            else
              63780439693581432131682304
        else
          if a.1 ≤ 5 then
            if a.1 ≤ 4 then
              510167961990663002048692224
            else
              336459789046631139073064960
          else
            if a.1 ≤ 6 then
              215873788207249966510374912
            else
              489050266372654641555963904
      else
        if a.1 ≤ 11 then
          if a.1 ≤ 9 then
            if a.1 ≤ 8 then
              198695349920614812638773248
            else
              351547205674541642409836544
          else
            if a.1 ≤ 10 then
              175105591298322412130349704
            else
              162942470033061978231575619
        else
          if a.1 ≤ 13 then
            if a.1 ≤ 12 then
              65637499910978505967739417
            else
              524986665951003690077262026
          else
            486110990989594659074967121
    else
      if a.1 ≤ 22 then
        if a.1 ≤ 18 then
          if a.1 ≤ 16 then
            if a.1 ≤ 15 then
              194043912278558707960055001
            else
              314373482317069440833300168
          else
            if a.1 ≤ 17 then
              39070004492696533526918722
            else
              312522258162630814586679827
        else
          if a.1 ≤ 20 then
            if a.1 ≤ 19 then
              24260211257187520332796059
            else
              457723944416420432
          else
            if a.1 ≤ 21 then
              203062224809202306
            else
              471505928343786513
      else
        if a.1 ≤ 26 then
          if a.1 ≤ 24 then
            if a.1 ≤ 23 then
              313388464972275849
            else
              201335079308624970
          else
            if a.1 ≤ 25 then
              293028725613199571
            else
              38351613467330200
        else
          if a.1 ≤ 28 then
            if a.1 ≤ 27 then
              306812904517514432
            else
              148695411298444803
          else
            36641784706969626
  unpackColor (by decide : 0 < 4) rowBits b.1

/-- Explicit `4`-coloring of `K_{10}^{3}` with no monochromatic quadrilateral (`r_{3}(C_4, 4) ≥ 11`). -/
theorem not_upper_three_four_ten : ¬ MultipartiteQuadrilateralRamseyUpper 3 4 10 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_three_four_ten (by decide)

private def witnessMatrix_four_four_six (a b : Fin (4 * 6)) : Fin 4 :=
  let rowBits : ℕ :=
    if a.1 ≤ 11 then
      if a.1 ≤ 5 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              1782421718953158508544
            else
              1424005024962448719872
          else
            1621692815778250752
        else
          if a.1 ≤ 4 then
            if a.1 ≤ 3 then
              1284415426419012665344
            else
              1429911221623727325184
          else
            160710996909758349312
      else
        if a.1 ≤ 8 then
          if a.1 ≤ 7 then
            if a.1 ≤ 6 then
              610387248043146707018
            else
              1875844713195428123265
          else
            599866044847738630864
        else
          if a.1 ≤ 10 then
            if a.1 ≤ 9 then
              176688146450160293592
            else
              1847131235935370453002
          else
            1402409947126275577027
    else
      if a.1 ≤ 17 then
        if a.1 ≤ 14 then
          if a.1 ≤ 13 then
            if a.1 ≤ 12 then
              612525578137811654147
            else
              1846169602457224610971
          else
            169641590766130241665
        else
          if a.1 ≤ 16 then
            if a.1 ≤ 15 then
              1920803255475685856456
            else
              1411356065632740970578
          else
            230638344146061428234
      else
        if a.1 ≤ 20 then
          if a.1 ≤ 19 then
            if a.1 ≤ 18 then
              7394911536842368
            else
              287137120231624
          else
            84321086309466
        else
          if a.1 ≤ 22 then
            if a.1 ≤ 21 then
              2542208748664337
            else
              7679566078358040
          else
            670241481040915
  unpackColor (by decide : 0 < 4) rowBits b.1

/-- Explicit `4`-coloring of `K_{6}^{4}` with no monochromatic quadrilateral (`r_{4}(C_4, 4) ≥ 7`). -/
theorem not_upper_four_four_six : ¬ MultipartiteQuadrilateralRamseyUpper 4 4 6 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_four_four_six (by decide)

private def witnessMatrix_five_four_four (a b : Fin (5 * 4)) : Fin 4 :=
  let rowBits : ℕ :=
    if a.1 ≤ 9 then
      if a.1 ≤ 4 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              331064257886564352
            else
              168991237379817472
          else
            470991209025503232
        else
          if a.1 ≤ 3 then
            7355262948347904
          else
            151508393650029059
      else
        if a.1 ≤ 7 then
          if a.1 ≤ 6 then
            if a.1 ≤ 5 then
              473476808348532760
            else
              56304496212443866
          else
            183240435374752905
        else
          if a.1 ≤ 8 then
            23443305897494161
          else
            20869830207645392
    else
      if a.1 ≤ 14 then
        if a.1 ≤ 12 then
          if a.1 ≤ 11 then
            if a.1 ≤ 10 then
              342561231413982289
            else
              486432946384380488
          else
            54324698446107155
        else
          if a.1 ≤ 13 then
            347058649824527882
          else
            455708005716463811
      else
        if a.1 ≤ 17 then
          if a.1 ≤ 16 then
            if a.1 ≤ 15 then
              295830209280647833
            else
              119367129965632
          else
            115448891127387
        else
          if a.1 ≤ 18 then
            6282619453578
          else
            84690314825930
  unpackColor (by decide : 0 < 4) rowBits b.1

/-- Explicit `4`-coloring of `K_{4}^{5}` with no monochromatic quadrilateral (`r_{5}(C_4, 4) ≥ 5`). -/
theorem not_upper_five_four_four : ¬ MultipartiteQuadrilateralRamseyUpper 5 4 4 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_five_four_four (by decide)

private def witnessMatrix_six_four_three (a b : Fin (6 * 3)) : Fin 4 :=
  let rowBits : ℕ :=
    if a.1 ≤ 8 then
      if a.1 ≤ 4 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              2925828359688704
            else
              3106887405674496
          else
            4860007159989760
        else
          if a.1 ≤ 3 then
            4513163764826305
          else
            7327284457898001
      else
        if a.1 ≤ 6 then
          if a.1 ≤ 5 then
            920363446042691
          else
            4539961223193115
        else
          if a.1 ≤ 7 then
            954523329831112
          else
            2582361166329344
    else
      if a.1 ≤ 13 then
        if a.1 ≤ 11 then
          if a.1 ≤ 10 then
            if a.1 ≤ 9 then
              5071497419633880
            else
              4786792643532434
          else
            6836213581611723
        else
          if a.1 ≤ 12 then
            2357354041747096
          else
            351872863502874
      else
        if a.1 ≤ 15 then
          if a.1 ≤ 14 then
            914811040867409
          else
            10118966345859
        else
          if a.1 ≤ 16 then
            13745260699738
          else
            96922514569
  unpackColor (by decide : 0 < 4) rowBits b.1

/-- Explicit `4`-coloring of `K_{3}^{6}` with no monochromatic quadrilateral (`r_{6}(C_4, 4) ≥ 4`). -/
theorem not_upper_six_four_three : ¬ MultipartiteQuadrilateralRamseyUpper 6 4 3 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_six_four_three (by decide)

private def witnessMatrix_nine_four_two (a b : Fin (9 * 2)) : Fin 4 :=
  let rowBits : ℕ :=
    if a.1 ≤ 8 then
      if a.1 ≤ 4 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              5113601660416
            else
              7683459365479488
          else
            677878197657608
        else
          if a.1 ≤ 3 then
            2331722904272915
          else
            683552671006865
      else
        if a.1 ≤ 6 then
          if a.1 ≤ 5 then
            2617946181206530
          else
            2295935988242114
        else
          if a.1 ≤ 7 then
            4785095307204171
          else
            6791348321789522
    else
      if a.1 ≤ 13 then
        if a.1 ≤ 11 then
          if a.1 ≤ 10 then
            if a.1 ≤ 9 then
              5393748783628939
            else
              2820865807090906
          else
            7425071166030019
        else
          if a.1 ≤ 12 then
            5457985569043978
          else
            637737564713537
      else
        if a.1 ≤ 15 then
          if a.1 ≤ 14 then
            7037494235870361
          else
            4786406195279056
        else
          if a.1 ≤ 16 then
            40907820802200
          else
            83727489466904
  unpackColor (by decide : 0 < 4) rowBits b.1

/-- Explicit `4`-coloring of `K_{2}^{9}` with no monochromatic quadrilateral (`r_{9}(C_4, 4) ≥ 3`). -/
theorem not_upper_nine_four_two : ¬ MultipartiteQuadrilateralRamseyUpper 9 4 2 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_nine_four_two (by decide)

private def witnessMatrix_seven_five_four (a b : Fin (7 * 4)) : Fin 5 :=
  let rowBits : ℕ :=
    if a.1 ≤ 13 then
      if a.1 ≤ 6 then
        if a.1 ≤ 3 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              7264515761449388953669632
            else
              7876990815304211557851136
          else
            if a.1 ≤ 2 then
              3141573208950317706129408
            else
              2494249413744120816091136
        else
          if a.1 ≤ 5 then
            if a.1 ≤ 4 then
              1064036238718857658763473
            else
              10351456352614471333578771
          else
            10634993193506178710111364
      else
        if a.1 ≤ 10 then
          if a.1 ≤ 8 then
            if a.1 ≤ 7 then
              615856407789850402489089
            else
              10957185155756690535493769
          else
            if a.1 ≤ 9 then
              1253274105960881306745122
            else
              418032359653094879003928
        else
          if a.1 ≤ 12 then
            if a.1 ≤ 11 then
              6139393776416229161767627
            else
              3189996664416404334751834
          else
            8625047429756780263547408
    else
      if a.1 ≤ 20 then
        if a.1 ≤ 17 then
          if a.1 ≤ 15 then
            if a.1 ≤ 14 then
              960728787227356869043812
            else
              5145021077851524908026068
          else
            if a.1 ≤ 16 then
              10098508634176913313743883
            else
              4892529626535535406237464
        else
          if a.1 ≤ 19 then
            if a.1 ≤ 18 then
              394550491573704392032353
            else
              7576045509389700217219288
          else
            4892372292206059277811715
      else
        if a.1 ≤ 24 then
          if a.1 ≤ 22 then
            if a.1 ≤ 21 then
              4996264336175626417452684
            else
              8580540247296493610616332
          else
            if a.1 ≤ 23 then
              2772029486732737370923650
            else
              1868372961278813016162
        else
          if a.1 ≤ 26 then
            if a.1 ≤ 25 then
              849742280809525888192
            else
              885606177350636875920
          else
            832847373493884551771
  unpackColor (by decide : 0 < 5) rowBits b.1

/-- Explicit `5`-coloring of `K_{4}^{7}` with no monochromatic quadrilateral (`r_{7}(C_4, 5) ≥ 5`). -/
theorem not_upper_seven_five_four : ¬ MultipartiteQuadrilateralRamseyUpper 7 5 4 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_seven_five_four (by decide)

private def witnessMatrix_eight_five_three (a b : Fin (8 * 3)) : Fin 5 :=
  let rowBits : ℕ :=
    if a.1 ≤ 11 then
      if a.1 ≤ 5 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              87845966488870922240
            else
              1958964939858531852800
          else
            1794261219341183860736
        else
          if a.1 ≤ 4 then
            if a.1 ≤ 3 then
              242753877330433671180
            else
              915600803833454788882
          else
            1328331152362740646082
      else
        if a.1 ≤ 8 then
          if a.1 ≤ 7 then
            if a.1 ≤ 6 then
              2678854819015932657665
            else
              779810675852138616080
          else
            2620635705676753089152
        else
          if a.1 ≤ 10 then
            if a.1 ≤ 9 then
              1431395448098551600416
            else
              898495820709124383312
          else
            332332202057744102604
    else
      if a.1 ≤ 17 then
        if a.1 ≤ 14 then
          if a.1 ≤ 13 then
            if a.1 ≤ 12 then
              1441462629133269731425
            else
              1772476216600472912986
          else
            1282536262985713189396
        else
          if a.1 ≤ 16 then
            if a.1 ≤ 15 then
              1994626267172932239588
            else
              1191418294023834711563
          else
            179027093087784044827
      else
        if a.1 ≤ 20 then
          if a.1 ≤ 19 then
            if a.1 ≤ 18 then
              1798562486266230253124
            else
              2434975580754935847049
          else
            2453424069737108481308
        else
          if a.1 ≤ 22 then
            if a.1 ≤ 21 then
              2366936584089515169
            else
              1301650488744298001
          else
            5242869053540864216
  unpackColor (by decide : 0 < 5) rowBits b.1

/-- Explicit `5`-coloring of `K_{3}^{8}` with no monochromatic quadrilateral (`r_{8}(C_4, 5) ≥ 4`). -/
theorem not_upper_eight_five_three : ¬ MultipartiteQuadrilateralRamseyUpper 8 5 3 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_eight_five_three (by decide)

private def witnessMatrix_twelve_five_two (a b : Fin (12 * 2)) : Fin 5 :=
  let rowBits : ℕ :=
    if a.1 ≤ 11 then
      if a.1 ≤ 5 then
        if a.1 ≤ 2 then
          if a.1 ≤ 1 then
            if a.1 ≤ 0 then
              914609995053226042112
            else
              1431953288033620473472
          else
            2594722832327100600340
        else
          if a.1 ≤ 4 then
            if a.1 ≤ 3 then
              1407023727302375153689
            else
              1276870010839143285850
          else
            2033215435440413999617
      else
        if a.1 ≤ 8 then
          if a.1 ≤ 7 then
            if a.1 ≤ 6 then
              669148000356749395108
            else
              1927854076099070796450
          else
            738489295088728770849
        else
          if a.1 ≤ 10 then
            if a.1 ≤ 9 then
              2546955711835254359264
            else
              897459932871713947682
          else
            168692323276800536664
    else
      if a.1 ≤ 17 then
        if a.1 ≤ 14 then
          if a.1 ≤ 13 then
            if a.1 ≤ 12 then
              1342075622487975049299
            else
              2365083965681635570761
          else
            332347639419071707348
        else
          if a.1 ≤ 16 then
            if a.1 ≤ 15 then
              2084520643192748066435
            else
              2679533728344184721603
          else
            2389177654188311889944
      else
        if a.1 ≤ 20 then
          if a.1 ≤ 19 then
            if a.1 ≤ 18 then
              1285512056315547288331
            else
              38051205192595949314
          else
            1844873693598074386577
        else
          if a.1 ≤ 22 then
            if a.1 ≤ 21 then
              590933720704374415451
            else
              1172220291917911772
          else
            12728406338068391185
  unpackColor (by decide : 0 < 5) rowBits b.1

/-- Explicit `5`-coloring of `K_{2}^{12}` with no monochromatic quadrilateral (`r_{12}(C_4, 5) ≥ 3`). -/
theorem not_upper_twelve_five_two : ¬ MultipartiteQuadrilateralRamseyUpper 12 5 2 :=
  not_multipartiteQuadrilateralRamseyUpper_of_validMatrix (by decide) witnessMatrix_twelve_five_two (by decide)

end TruthMines.MultipartiteQuadrilateralRamsey
