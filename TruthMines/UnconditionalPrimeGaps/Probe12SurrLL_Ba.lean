import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Ba2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_bxc3_p0 : List (List Int) := [
  [
    Int.ofNat 36295891452664, Int.negSucc 133442338425813, Int.ofNat 255770858605017, Int.negSucc 318438988141202, Int.ofNat 254534733974180, Int.negSucc 104730847955910, Int.negSucc 33312296011740, Int.ofNat 93345357839135,
    Int.negSucc 79366268261114, Int.ofNat 36842924563399, Int.negSucc 4369661442269, Int.negSucc 7519082009145, Int.ofNat 6811216078125, Int.negSucc 3247739163666, Int.ofNat 1012584634975, Int.negSucc 215473098983,
    Int.ofNat 32150541310, Int.negSucc 2796239035, Int.negSucc 367313120, Int.ofNat 387218043, Int.negSucc 551425740, Int.negSucc 40751181, Int.ofNat 1113271740, Int.negSucc 894116009,
    Int.negSucc 511340178, Int.ofNat 974448545, Int.negSucc 14446767, Int.negSucc 602615241, Int.ofNat 141582117, Int.ofNat 286173968, Int.negSucc 92676420, Int.negSucc 120290154,
    Int.ofNat 33490822, Int.ofNat 46651586, Int.negSucc 4056025, Int.negSucc 15266118, Int.negSucc 3937684, Int.ofNat 2733882, Int.ofNat 3433765, Int.ofNat 1255029,
    Int.negSucc 1447855, Int.negSucc 1793790, Int.ofNat 177095, Int.ofNat 1328871, Int.ofNat 303807, Int.negSucc 822988, Int.negSucc 366906, Int.ofNat 507730,
    Int.ofNat 273121, Int.negSucc 343302, Int.negSucc 148677, Int.ofNat 257611, Int.ofNat 30951, Int.negSucc 183021, Int.ofNat 57549, Int.ofNat 77786,
    Int.negSucc 72451, Int.ofNat 12235, Int.ofNat 25092, Int.negSucc 26409, Int.ofNat 8039, Int.ofNat 2793, Int.negSucc 4555, Int.ofNat 3274,
    Int.negSucc 1027, Int.ofNat 112, Int.ofNat 150, Int.negSucc 155, Int.ofNat 69, Int.negSucc 34, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 152751176572411, Int.ofNat 245083773594670, Int.negSucc 105691676380862, Int.negSucc 23210462410428, Int.ofNat 77020248033545, Int.negSucc 56704688805596, Int.ofNat 8918560222669, Int.ofNat 22612207173243,
    Int.negSucc 25835224900017, Int.ofNat 13622239572840, Int.negSucc 1925258910707, Int.negSucc 2950365030701, Int.ofNat 2883941822591, Int.negSucc 1465005737738, Int.ofNat 487817364319, Int.negSucc 111017549933,
    Int.ofNat 19293204888, Int.negSucc 4040940067, Int.ofNat 388136158, Int.ofNat 1094127972, Int.negSucc 619738847, Int.negSucc 739768471, Int.ofNat 1367912082, Int.negSucc 568533174,
    Int.negSucc 657458894, Int.ofNat 811312893, Int.ofNat 16810022, Int.negSucc 475487537, Int.ofNat 139786010, Int.ofNat 193959934, Int.negSucc 94188793, Int.negSucc 68017736,
    Int.ofNat 38343203, Int.ofNat 23607560, Int.negSucc 10767653, Int.negSucc 8136590, Int.ofNat 1672822, Int.ofNat 2280576, Int.ofNat 141744, Int.negSucc 151517,
    Int.negSucc 66355, Int.negSucc 404692, Int.negSucc 154603, Int.ofNat 396228, Int.ofNat 221472, Int.negSucc 276963, Int.negSucc 188918, Int.ofNat 189767,
    Int.ofNat 121526, Int.negSucc 142613, Int.negSucc 55034, Int.ofNat 117383, Int.ofNat 2631, Int.negSucc 88979, Int.ofNat 27570, Int.ofNat 39652,
    Int.negSucc 26681, Int.ofNat 5533, Int.ofNat 7665, Int.negSucc 13239, Int.ofNat 2897, Int.ofNat 1405, Int.negSucc 1386, Int.ofNat 1674,
    Int.negSucc 313, Int.ofNat 60, Int.ofNat 40, Int.negSucc 81, Int.ofNat 16, Int.negSucc 18, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 372131241304894, Int.ofNat 790069939794482, Int.negSucc 852476000261981, Int.ofNat 788598551725275, Int.negSucc 542914009187933, Int.ofNat 208897432749513, Int.ofNat 56768167990056, Int.negSucc 164438897177890,
    Int.ofNat 138938708418787, Int.negSucc 65016911925812, Int.ofNat 9118306899079, Int.ofNat 11573008549293, Int.negSucc 10874979592195, Int.ofNat 5217643091610, Int.negSucc 1633068227825, Int.ofNat 351084701153,
    Int.negSucc 49862933221, Int.negSucc 179011606, Int.ofNat 1824213421, Int.ofNat 1318981273, Int.negSucc 117127809, Int.negSucc 1506358632, Int.ofNat 430170030, Int.ofNat 907517144,
    Int.negSucc 333492547, Int.negSucc 544945927, Int.ofNat 168176518, Int.ofNat 373013989, Int.negSucc 92743046, Int.negSucc 233925981, Int.ofNat 46174156, Int.ofNat 122923549,
    Int.negSucc 9778846, Int.negSucc 52874295, Int.negSucc 8693040, Int.ofNat 16508767, Int.ofNat 11656265, Int.negSucc 1164397, Int.negSucc 7926770, Int.negSucc 3319314,
    Int.ofNat 3743363, Int.ofNat 3412515, Int.negSucc 1189901, Int.negSucc 2373806, Int.ofNat 88785, Int.ofNat 1429041, Int.ofNat 227267, Int.negSucc 833639,
    Int.negSucc 225977, Int.ofNat 505312, Int.ofNat 135454, Int.negSucc 329816, Int.negSucc 18944, Int.ofNat 205953, Int.negSucc 87799, Int.negSucc 73081,
    Int.ofNat 104616, Int.negSucc 23303, Int.negSucc 34219, Int.ofNat 30007, Int.negSucc 13217, Int.negSucc 1783, Int.ofNat 6514, Int.negSucc 3623,
    Int.ofNat 1706, Int.negSucc 224, Int.negSucc 186, Int.ofNat 142, Int.negSucc 105, Int.ofNat 32, Int.negSucc 15, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 82377018507767, Int.ofNat 254458167908587, Int.negSucc 443820747823617, Int.ofNat 565978517205200, Int.negSucc 512289077107783, Int.ofNat 312635389803451, Int.negSucc 89241803552132, Int.negSucc 52011242794871,
    Int.ofNat 87596368001958, Int.negSucc 60150698200072, Int.ofNat 22547322116493, Int.negSucc 1056325525847, Int.negSucc 4445012084931, Int.ofNat 3140254904625, Int.negSucc 1237450060759, Int.ofNat 326896693106,
    Int.negSucc 58870964427, Int.ofNat 3905484475, Int.ofNat 1183251920, Int.ofNat 1138072561, Int.negSucc 610408261, Int.negSucc 1115344274, Int.ofNat 1026571012, Int.ofNat 136660579,
    Int.negSucc 505457142, Int.ofNat 124037685, Int.ofNat 72867763, Int.negSucc 18858364, Int.ofNat 38595252, Int.negSucc 49603869, Int.negSucc 34273982, Int.ofNat 46696997,
    Int.ofNat 22535688, Int.negSucc 24720044, Int.negSucc 16128649, Int.ofNat 8280993, Int.ofNat 10844866, Int.negSucc 438447, Int.negSucc 6108003, Int.negSucc 1916282,
    Int.ofNat 2754895, Int.ofNat 1917133, Int.negSucc 921684, Int.negSucc 1316766, Int.ofNat 136685, Int.ofNat 785359, Int.ofNat 110675, Int.negSucc 456881,
    Int.negSucc 137603, Int.ofNat 280368, Int.ofNat 93079, Int.negSucc 186044, Int.negSucc 21976, Int.ofNat 115595, Int.negSucc 47487, Int.negSucc 40351,
    Int.ofNat 63076, Int.negSucc 12949, Int.negSucc 22412, Int.ofNat 16892, Int.negSucc 7817, Int.negSucc 1200, Int.ofNat 4362, Int.negSucc 2110,
    Int.ofNat 1073, Int.negSucc 99, Int.negSucc 157, Int.ofNat 99, Int.negSucc 80, Int.ofNat 23, Int.negSucc 12, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 376291910047399, Int.negSucc 701230633985240, Int.ofNat 547425670587876, Int.negSucc 310276528856652, Int.ofNat 51945637746131, Int.ofNat 140505399302032, Int.negSucc 211026729940054, Int.ofNat 172370517365755,
    Int.negSucc 87560118300350, Int.ofNat 17588123159429, Int.ofNat 13838721694686, Int.negSucc 16409425413411, Int.ofNat 9068835243869, Int.negSucc 3099976399019, Int.ofNat 610863773451, Int.negSucc 28016395227,
    Int.negSucc 19321353020, Int.ofNat 5513367856, Int.negSucc 361543518, Int.ofNat 617861317, Int.negSucc 1273306846, Int.negSucc 122684794, Int.ofNat 1944151449, Int.negSucc 1407634197,
    Int.negSucc 773309024, Int.ofNat 1430793624, Int.negSucc 71678908, Int.negSucc 813786348, Int.ofNat 232145109, Int.ofNat 354941040, Int.negSucc 141848087, Int.negSucc 138958545,
    Int.ofNat 53060458, Int.ofNat 51598589, Int.negSucc 11131799, Int.negSucc 16670216, Int.negSucc 1170788, Int.ofNat 3140200, Int.ofNat 2132425, Int.ofNat 1141759,
    Int.negSucc 743588, Int.negSucc 1751610, Int.negSucc 220321, Int.ofNat 1297766, Int.ofNat 528027, Int.negSucc 799461, Int.negSucc 493273, Int.ofNat 498369,
    Int.ofNat 341542, Int.negSucc 348181, Int.negSucc 181078, Int.ofNat 273225, Int.ofNat 42346, Int.negSucc 203600, Int.ofNat 56341, Int.ofNat 92685,
    Int.negSucc 74283, Int.ofNat 9232, Int.ofNat 26501, Int.negSucc 28895, Int.ofNat 7640, Int.ofNat 3667, Int.negSucc 4614, Int.ofNat 3547,
    Int.negSucc 964, Int.ofNat 80, Int.ofNat 151, Int.negSucc 170, Int.ofNat 63, Int.negSucc 35, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 500212696982239, Int.negSucc 1020830033724818, Int.ofNat 1015727505523561, Int.negSucc 865020250669476, Int.ofNat 540940596265973, Int.negSucc 158025593278892, Int.negSucc 121095793371289, Int.ofNat 216030158600582,
    Int.negSucc 168003137556140, Int.ofNat 75233555396235, Int.negSucc 9400868714129, Int.negSucc 13958667577538, Int.ofNat 12624756221205, Int.negSucc 5873006457841, Int.ofNat 1713966620095, Int.negSucc 297709930718,
    Int.ofNat 18455223190, Int.ofNat 4622763354, Int.negSucc 1181921193, Int.ofNat 446784947, Int.negSucc 1345781220, Int.ofNat 364197703, Int.ofNat 1929248022, Int.negSucc 1910214061,
    Int.negSucc 579842426, Int.ofNat 1723687005, Int.negSucc 255098044, Int.negSucc 947115122, Int.ofNat 335552216, Int.ofNat 415472427, Int.negSucc 183131412, Int.negSucc 168889587,
    Int.ofNat 62416462, Int.ofNat 65725357, Int.negSucc 8633352, Int.negSucc 21631176, Int.negSucc 5650492, Int.ofNat 3499661, Int.ofNat 5227221, Int.ofNat 2365484,
    Int.negSucc 2188170, Int.negSucc 3071193, Int.ofNat 215222, Int.ofNat 2254427, Int.ofNat 523428, Int.negSucc 1400808, Int.negSucc 602488, Int.ofNat 866694,
    Int.ofNat 435307, Int.negSucc 582298, Int.negSucc 224428, Int.ofNat 429668, Int.ofNat 31661, Int.negSucc 299137, Int.ofNat 104882, Int.ofNat 124184,
    Int.negSucc 119336, Int.ofNat 21677, Int.ofNat 38776, Int.negSucc 43361, Int.ofNat 13774, Int.ofNat 4465, Int.negSucc 7272, Int.ofNat 5406,
    Int.negSucc 1717, Int.ofNat 177, Int.ofNat 243, Int.negSucc 263, Int.ofNat 116, Int.negSucc 58, Int.ofNat 16, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 45848509249343, Int.negSucc 149892946779517, Int.ofNat 282566803653023, Int.negSucc 395284785394006, Int.ofNat 409770294994387, Int.negSucc 315621510345452, Int.ofNat 167632237328878, Int.negSucc 38281177687129,
    Int.negSucc 30968252122933, Int.ofNat 43722138904166, Int.negSucc 28484481419421, Int.ofNat 11011738559254, Int.negSucc 1664872043609, Int.negSucc 809029396349, Int.ofNat 608461997025, Int.negSucc 169341618976,
    Int.ofNat 13348678263, Int.ofNat 3040726345, Int.negSucc 331931543, Int.ofNat 719912668, Int.negSucc 714424140, Int.negSucc 125694535, Int.ofNat 606734171, Int.negSucc 498802492,
    Int.ofNat 119143421, Int.ofNat 236617884, Int.negSucc 295159038, Int.ofNat 40011180, Int.ofNat 165402873, Int.negSucc 91190831, Int.negSucc 56122096, Int.ofNat 54453210,
    Int.ofNat 15625158, Int.negSucc 21022058, Int.negSucc 5977026, Int.ofNat 5330941, Int.ofNat 3607294, Int.negSucc 137007, Int.negSucc 2215548, Int.negSucc 916636,
    Int.ofNat 1161564, Int.ofNat 793317, Int.negSucc 528185, Int.negSucc 499526, Int.ofNat 225590, Int.ofNat 270502, Int.negSucc 97601, Int.negSucc 126946,
    Int.ofNat 39019, Int.ofNat 46594, Int.negSucc 3625, Int.negSucc 9063, Int.negSucc 11478, Int.negSucc 3150, Int.ofNat 2581, Int.ofNat 5587,
    Int.ofNat 8132, Int.negSucc 2693, Int.negSucc 4394, Int.negSucc 1218, Int.negSucc 926, Int.ofNat 854, Int.ofNat 469, Int.ofNat 356,
    Int.ofNat 136, Int.negSucc 67, Int.ofNat 25, Int.negSucc 57, Int.ofNat 7, Int.negSucc 13, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 396832220291357, Int.ofNat 765513672998423, Int.negSucc 657872427501606, Int.ofNat 442270510184923, Int.negSucc 153946472288172, Int.negSucc 104019606979905, Int.ofNat 235066980853161, Int.negSucc 222811375449266,
    Int.ofNat 130683020190740, Int.negSucc 39468541244168, Int.negSucc 8901231085961, Int.ofNat 18376047439989, Int.negSucc 11410991285036, Int.ofNat 4146158635340, Int.negSucc 877667728604, Int.ofNat 90056454332,
    Int.negSucc 10656480278, Int.ofNat 4865969617, Int.negSucc 203993310, Int.ofNat 904179828, Int.negSucc 782932099, Int.negSucc 439307538, Int.ofNat 348037955, Int.ofNat 118479501,
    Int.ofNat 230771363, Int.negSucc 374909009, Int.negSucc 223099740, Int.ofNat 437700115, Int.ofNat 66792747, Int.negSucc 299060712, Int.negSucc 5175925, Int.ofNat 152965930,
    Int.ofNat 6635628, Int.negSucc 63918883, Int.negSucc 14543274, Int.ofNat 20684615, Int.ofNat 13806418, Int.negSucc 3114234, Int.negSucc 8644674, Int.negSucc 2205563,
    Int.ofNat 3945258, Int.ofNat 2724498, Int.negSucc 1233620, Int.negSucc 1947530, Int.ofNat 85200, Int.ofNat 1171299, Int.ofNat 253427, Int.negSucc 687067,
    Int.negSucc 266061, Int.ofNat 434119, Int.ofNat 178683, Int.negSucc 306081, Int.negSucc 55810, Int.ofNat 206118, Int.negSucc 63879, Int.negSucc 80888,
    Int.ofNat 97012, Int.negSucc 17726, Int.negSucc 36822, Int.ofNat 29317, Int.negSucc 10822, Int.negSucc 2550, Int.ofNat 6631, Int.negSucc 3544,
    Int.ofNat 1474, Int.negSucc 157, Int.negSucc 224, Int.ofNat 153, Int.negSucc 103, Int.ofNat 33, Int.negSucc 14, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p1 : List (List Int) := [
  [
    Int.negSucc 313966034854773, Int.ofNat 648131280106467, Int.negSucc 667786308000683, Int.ofNat 607477137439952, Int.negSucc 433896710042510, Int.ofNat 199029296794761, Int.ofNat 1167929964064, Int.negSucc 101646700745398,
    Int.ofNat 105727944694228, Int.negSucc 62646457260035, Int.ofNat 20532326103819, Int.ofNat 669825067459, Int.negSucc 4934801774144, Int.ofNat 2891639575916, Int.negSucc 873223756002, Int.ofNat 128076745510,
    Int.negSucc 9643940758, Int.ofNat 6620067007, Int.negSucc 2178202307, Int.ofNat 663364957, Int.negSucc 1352113638, Int.ofNat 437810129, Int.ofNat 851466072, Int.negSucc 903812920,
    Int.ofNat 167022273, Int.ofNat 361186611, Int.negSucc 337539729, Int.ofNat 17854057, Int.ofNat 177225482, Int.negSucc 89371112, Int.negSucc 63596402, Int.ofNat 58410689,
    Int.ofNat 24327003, Int.negSucc 26452690, Int.negSucc 13574993, Int.ofNat 9232697, Int.ofNat 8736893, Int.negSucc 1921157, Int.negSucc 5035527, Int.negSucc 489009,
    Int.ofNat 2422731, Int.ofNat 908100, Int.negSucc 949563, Int.negSucc 721947, Int.ofNat 276937, Int.ofNat 465621, Int.negSucc 27855, Int.negSucc 283911,
    Int.negSucc 39349, Int.ofNat 178326, Int.ofNat 39869, Int.negSucc 116964, Int.negSucc 10237, Int.ofNat 66415, Int.negSucc 27746, Int.negSucc 16377,
    Int.ofNat 37514, Int.negSucc 12147, Int.negSucc 13513, Int.ofNat 9762, Int.negSucc 4786, Int.ofNat 39, Int.ofNat 2684, Int.negSucc 1231,
    Int.ofNat 663, Int.negSucc 106, Int.negSucc 101, Int.ofNat 54, Int.negSucc 52, Int.ofNat 14, Int.negSucc 8, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 100036068671572, Int.negSucc 165502123902011, Int.ofNat 65519768508268, Int.ofNat 77411746785083, Int.negSucc 210925467331820, Int.ofNat 274445208078994, Int.negSucc 243194004118268, Int.ofNat 148302055287588,
    Int.negSucc 49750322209850, Int.negSucc 9608233968641, Int.ofNat 25427450198996, Int.negSucc 18042838451050, Int.ofNat 7537817316245, Int.negSucc 1885829950047, Int.ofNat 250655176312, Int.negSucc 37973047919,
    Int.ofNat 16408581788, Int.ofNat 3644443812, Int.negSucc 4497776306, Int.ofNat 757020345, Int.negSucc 1646728209, Int.ofNat 1508621922, Int.ofNat 1216347142, Int.negSucc 2148050473,
    Int.ofNat 117408261, Int.ofNat 1329187769, Int.negSucc 445057843, Int.negSucc 597101509, Int.ofNat 289219762, Int.ofNat 250051774, Int.negSucc 121019126, Int.negSucc 107668198,
    Int.ofNat 33299696, Int.ofNat 43643567, Int.negSucc 923354, Int.negSucc 13198019, Int.negSucc 5687789, Int.ofNat 450776, Int.ofNat 3913398, Int.ofNat 3163405,
    Int.negSucc 1295851, Int.negSucc 3054043, Int.negSucc 155682, Int.ofNat 2046084, Int.ofNat 604783, Int.negSucc 1204212, Int.negSucc 573329, Int.ofNat 712323,
    Int.ofNat 387906, Int.negSucc 459308, Int.negSucc 195415, Int.ofNat 331006, Int.ofNat 32249, Int.negSucc 233717, Int.ofNat 80382, Int.ofNat 103292,
    Int.negSucc 93830, Int.ofNat 11809, Int.ofNat 30879, Int.negSucc 33063, Int.ofNat 10409, Int.ofNat 4150, Int.negSucc 5580, Int.ofNat 4032,
    Int.negSucc 1280, Int.ofNat 82, Int.ofNat 179, Int.negSucc 195, Int.ofNat 83, Int.negSucc 40, Int.ofNat 11, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 323985500792616, Int.negSucc 638445464285204, Int.ofNat 580792203058609, Int.negSucc 428810850015712, Int.ofNat 192553296575938, Int.ofNat 44623599770966, Int.negSucc 187504131272588, Int.ofNat 203153947911581,
    Int.negSucc 134829132809522, Int.ofNat 53502974686742, Int.negSucc 3676680754422, Int.negSucc 11201112533883, Int.ofNat 8547995765417, Int.negSucc 3383880205407, Int.ofNat 797097091675, Int.negSucc 130795824230,
    Int.ofNat 33393873783, Int.negSucc 5572037121, Int.negSucc 3930322597, Int.ofNat 1628096578, Int.negSucc 1138976605, Int.ofNat 1898045009, Int.negSucc 173614477, Int.negSucc 1714333720,
    Int.ofNat 1025420664, Int.ofNat 605998661, Int.negSucc 733671438, Int.negSucc 94813583, Int.ofNat 308634018, Int.ofNat 6345112, Int.negSucc 90447402, Int.negSucc 12470481,
    Int.ofNat 13221689, Int.ofNat 12919549, Int.ofNat 7091635, Int.negSucc 5924772, Int.negSucc 8497281, Int.ofNat 149732, Int.ofNat 5233977, Int.ofNat 2149175,
    Int.negSucc 2219382, Int.negSucc 2221811, Int.ofNat 525176, Int.ofNat 1566017, Int.ofNat 152507, Int.negSucc 956486, Int.negSucc 301883, Int.ofNat 580438,
    Int.ofNat 238662, Int.negSucc 381356, Int.negSucc 116551, Int.ofNat 275184, Int.negSucc 5673, Int.negSucc 187302, Int.ofNat 84972, Int.ofNat 76703,
    Int.negSucc 81344, Int.ofNat 14544, Int.ofNat 23551, Int.negSucc 28856, Int.ofNat 10262, Int.ofNat 3344, Int.negSucc 5031, Int.ofNat 3802,
    Int.negSucc 1268, Int.ofNat 62, Int.ofNat 207, Int.negSucc 220, Int.ofNat 102, Int.negSucc 49, Int.ofNat 15, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 129793757748030, Int.negSucc 278857966209873, Int.ofNat 319460605159256, Int.negSucc 340816330840527, Int.ofNat 306840984014609, Int.negSucc 213660885941474, Int.ofNat 95063751058722, Int.ofNat 1342783450461,
    Int.negSucc 47404803286688, Int.ofNat 48278602423490, Int.negSucc 28859180544487, Int.ofNat 10941471845831, Int.negSucc 2139410124080, Int.negSucc 113550031440, Int.ofNat 148054793263, Int.negSucc 23793527422,
    Int.ofNat 17220251628, Int.negSucc 14184656965, Int.ofNat 1003308305, Int.ofNat 2585901709, Int.negSucc 815980194, Int.ofNat 969417512, Int.negSucc 1597269816, Int.ofNat 242435299,
    Int.ofNat 1462296403, Int.negSucc 1078048033, Int.negSucc 499686144, Int.ofNat 856082170, Int.ofNat 12070875, Int.negSucc 429795432, Int.ofNat 68795814, Int.ofNat 170912965,
    Int.negSucc 35783566, Int.negSucc 59008293, Int.ofNat 7707460, Int.ofNat 17331469, Int.ofNat 1854704, Int.negSucc 3317938, Int.negSucc 2492920, Int.negSucc 552637,
    Int.ofNat 1143933, Int.ofNat 1086190, Int.negSucc 177066, Int.negSucc 790590, Int.negSucc 201485, Int.ofNat 463581, Int.ofNat 269846, Int.negSucc 274278,
    Int.negSucc 225310, Int.ofNat 189619, Int.ofNat 156532, Int.negSucc 153389, Int.negSucc 78550, Int.ofNat 116576, Int.negSucc 4050, Int.negSucc 52954,
    Int.ofNat 44350, Int.negSucc 3434, Int.negSucc 23589, Int.ofNat 13889, Int.negSucc 2873, Int.negSucc 1838, Int.ofNat 3463, Int.negSucc 1432,
    Int.ofNat 476, Int.negSucc 33, Int.negSucc 113, Int.ofNat 41, Int.negSucc 30, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 164782466135901, Int.ofNat 309678958242233, Int.negSucc 236746306020637, Int.ofNat 98737431097291, Int.ofNat 71269367733224, Int.negSucc 200061682950435, Int.ofNat 231203430703292, Int.negSucc 171516234756930,
    Int.ofNat 78570333843405, Int.negSucc 8800850846770, Int.negSucc 18772591549420, Int.ofNat 17792334054567, Int.negSucc 8878872823174, Int.ofNat 2817224105188, Int.negSucc 600633988674, Int.ofNat 109233578637,
    Int.negSucc 12594708371, Int.negSucc 13195843832, Int.ofNat 7281076793, Int.ofNat 1224087854, Int.negSucc 1626488346, Int.ofNat 816350921, Int.negSucc 1600379849, Int.ofNat 966926315,
    Int.ofNat 1152836061, Int.negSucc 1520762000, Int.negSucc 176226565, Int.ofNat 1015102529, Int.negSucc 153339075, Int.negSucc 485912834, Int.ofNat 119968368, Int.ofNat 201448944,
    Int.negSucc 39805208, Int.negSucc 76909670, Int.negSucc 457442, Int.ofNat 24816248, Int.ofNat 9490364, Int.negSucc 4413599, Int.negSucc 6759713, Int.negSucc 1927096,
    Int.ofNat 2712801, Int.ofNat 2748478, Int.negSucc 343478, Int.negSucc 2026704, Int.negSucc 531934, Int.ofNat 1262847, Int.ofNat 654113, Int.negSucc 797362,
    Int.negSucc 500915, Int.ofNat 557903, Int.ofNat 293693, Int.negSucc 424147, Int.negSucc 91971, Int.ofNat 292806, Int.negSucc 72472, Int.negSucc 117714,
    Int.ofNat 118479, Int.negSucc 20155, Int.negSucc 47458, Int.ofNat 39143, Int.negSucc 11798, Int.negSucc 4119, Int.ofNat 8333, Int.negSucc 4697,
    Int.ofNat 1630, Int.negSucc 123, Int.negSucc 322, Int.ofNat 227, Int.negSucc 129, Int.ofNat 48, Int.negSucc 17, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 211723854259685, Int.ofNat 424202281411550, Int.negSucc 404333794754656, Int.ofNat 324951973098682, Int.negSucc 181703689142443, Int.ofNat 22281325680682, Int.ofNat 88748574748689, Int.negSucc 120109643122649,
    Int.ofNat 90381112030615, Int.negSucc 42594373885415, Int.ofNat 8787463075074, Int.ofNat 4040906133995, Int.negSucc 4490545592484, Int.ofNat 2006512030674, Int.negSucc 525821657476, Int.ofNat 103894245209,
    Int.negSucc 25746445085, Int.negSucc 2727298006, Int.ofNat 9655593392, Int.negSucc 3008377004, Int.negSucc 1545944764, Int.ofNat 1609367433, Int.negSucc 959815506, Int.ofNat 501933953,
    Int.ofNat 278174623, Int.negSucc 746328783, Int.ofNat 299085700, Int.ofNat 327476592, Int.negSucc 295954940, Int.negSucc 74896532, Int.ofNat 147630389, Int.ofNat 8722746,
    Int.negSucc 53034310, Int.negSucc 2516991, Int.ofNat 14282830, Int.ofNat 3091527, Int.negSucc 1982474, Int.negSucc 2143113, Int.negSucc 756271, Int.ofNat 872121,
    Int.ofNat 775179, Int.negSucc 117981, Int.negSucc 369683, Int.negSucc 159130, Int.ofNat 92822, Int.ofNat 210916, Int.ofNat 21919, Int.negSucc 195696,
    Int.negSucc 39884, Int.ofNat 167419, Int.ofNat 17962, Int.negSucc 127469, Int.ofNat 11877, Int.ofNat 68216, Int.negSucc 30922, Int.negSucc 9964,
    Int.ofNat 28522, Int.negSucc 15759, Int.negSucc 9420, Int.ofNat 9966, Int.negSucc 3861, Int.ofNat 204, Int.ofNat 2376, Int.negSucc 1383,
    Int.ofNat 543, Int.negSucc 79, Int.negSucc 134, Int.ofNat 87, Int.negSucc 59, Int.ofNat 22, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 23410989372286, Int.negSucc 32169363071334, Int.negSucc 13641621206795, Int.ofNat 84712983229349, Int.negSucc 152906744816176, Int.ofNat 179857732557676, Int.negSucc 149094017074158, Int.ofNat 81830159013484,
    Int.negSucc 17906189731688, Int.negSucc 16432186593945, Int.ofNat 21739110801453, Int.negSucc 13679142436506, Int.ofNat 5532055774075, Int.negSucc 1501304243996, Int.ofNat 288793018134, Int.negSucc 38823888041,
    Int.negSucc 11904802701, Int.ofNat 9158857835, Int.ofNat 5453689127, Int.negSucc 7023693836, Int.ofNat 620724245, Int.ofNat 2282397975, Int.negSucc 844038072, Int.negSucc 343277966,
    Int.negSucc 165583633, Int.ofNat 375708576, Int.ofNat 339678341, Int.negSucc 499257476, Int.negSucc 147930790, Int.ofNat 364442588, Int.ofNat 34602011, Int.negSucc 188522240,
    Int.negSucc 14510125, Int.ofNat 77190203, Int.ofNat 16478259, Int.negSucc 24035569, Int.negSucc 14203535, Int.ofNat 3219724, Int.ofNat 8620554, Int.ofNat 2756301,
    Int.negSucc 3845976, Int.negSucc 3163930, Int.ofNat 1158334, Int.ofNat 2169855, Int.negSucc 48543, Int.negSucc 1244210, Int.negSucc 262414, Int.ofNat 683306,
    Int.ofNat 260665, Int.negSucc 400904, Int.negSucc 163989, Int.ofNat 275674, Int.ofNat 36886, Int.negSucc 198602, Int.ofNat 73083, Int.ofNat 92148,
    Int.negSucc 91338, Int.ofNat 8362, Int.ofNat 30692, Int.negSucc 29089, Int.ofNat 10013, Int.ofNat 4024, Int.negSucc 5399, Int.ofNat 3504,
    Int.negSucc 1217, Int.ofNat 53, Int.ofNat 164, Int.negSucc 163, Int.ofNat 74, Int.negSucc 32, Int.ofNat 9, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 120346014358947, Int.negSucc 235529698504198, Int.ofNat 208959877097098, Int.negSucc 143903739420847, Int.ofNat 46217946400740, Int.ofNat 48880367870573, Int.negSucc 102172738486905, Int.ofNat 101132689191439,
    Int.negSucc 65544475239539, Int.ofNat 26544932195975, Int.negSucc 3109197884393, Int.negSucc 4067909530364, Int.ofNat 3268352894263, Int.negSucc 1290735985481, Int.ofNat 321464580374, Int.negSucc 62101545075,
    Int.ofNat 1950057189, Int.ofNat 12259100484, Int.negSucc 2595440036, Int.negSucc 6878996825, Int.ofNat 5162620097, Int.ofNat 439591391, Int.negSucc 2602870926, Int.ofNat 1319251569,
    Int.ofNat 325598409, Int.negSucc 692295691, Int.ofNat 250222529, Int.ofNat 117264177, Int.negSucc 165758782, Int.ofNat 42830914, Int.ofNat 63503624, Int.negSucc 44029133,
    Int.negSucc 26850443, Int.ofNat 23997391, Int.ofNat 15790043, Int.negSucc 10189748, Int.negSucc 9961628, Int.ofNat 3020018, Int.ofNat 5616803, Int.negSucc 110371,
    Int.negSucc 2680672, Int.negSucc 638603, Int.ofNat 1028574, Int.ofNat 588973, Int.negSucc 256325, Int.negSucc 389287, Int.negSucc 32730, Int.ofNat 241860,
    Int.ofNat 97526, Int.negSucc 161439, Int.negSucc 67751, Int.ofNat 119663, Int.ofNat 2037, Int.negSucc 84522, Int.ofNat 49441, Int.ofNat 36668,
    Int.negSucc 48020, Int.ofNat 6501, Int.ofNat 12802, Int.negSucc 14665, Int.ofNat 6456, Int.ofNat 1929, Int.negSucc 2853, Int.ofNat 2043,
    Int.negSucc 774, Int.ofNat 13, Int.ofNat 124, Int.negSucc 131, Int.ofNat 64, Int.negSucc 29, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 104866185329231, Int.negSucc 214410948591316, Int.ofNat 217651089591478, Int.negSucc 198198130576095, Int.ofNat 146481786929889, Int.negSucc 75885354226896, Int.ofNat 13071512626432, Int.ofNat 22056390670688,
    Int.negSucc 28188966047535, Int.ofNat 18277343741559, Int.negSucc 6693016819256, Int.ofNat 372487124330, Int.ofNat 1103899789263, Int.negSucc 673203530125, Int.ofNat 203143225528, Int.negSucc 44705897849,
    Int.ofNat 9717389538, Int.ofNat 7721785232, Int.negSucc 9599850133, Int.negSucc 402609754, Int.ofNat 6497859446, Int.negSucc 3891030549, Int.negSucc 1160827782, Int.ofNat 2714980183,
    Int.negSucc 854697393, Int.negSucc 831414063, Int.ofNat 654951764, Int.ofNat 86533797, Int.negSucc 204642571, Int.ofNat 17657174, Int.ofNat 16100249, Int.negSucc 210311,
    Int.ofNat 21489570, Int.negSucc 5489719, Int.negSucc 18001744, Int.ofNat 1851492, Int.ofNat 9606575, Int.ofNat 1122092, Int.negSucc 3702282, Int.negSucc 1806568,
    Int.ofNat 718455, Int.ofNat 1372988, Int.ofNat 372397, Int.negSucc 791365, Int.negSucc 580765, Int.ofNat 415644, Int.ofNat 489375, Int.negSucc 250442,
    Int.negSucc 334817, Int.ofNat 199768, Int.ofNat 195683, Int.negSucc 184127, Int.negSucc 83787, Int.ofNat 147930, Int.negSucc 4151, Int.negSucc 71562,
    Int.ofNat 44283, Int.ofNat 11, Int.negSucc 25733, Int.ofNat 17433, Int.negSucc 2039, Int.negSucc 3357, Int.ofNat 4118, Int.negSucc 2001,
    Int.ofNat 441, Int.ofNat 85, Int.negSucc 216, Int.ofNat 124, Int.negSucc 63, Int.ofNat 22, Int.negSucc 7, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 135638174830365, Int.ofNat 259223178018339, Int.negSucc 206948475144539, Int.ofNat 94966522287166, Int.ofNat 52750505506151, Int.negSucc 169838469695178, Int.ofNat 201466040083496, Int.negSucc 150631445194897,
    Int.ofNat 68523716031378, Int.negSucc 6554235967186, Int.negSucc 17728856726828, Int.ofNat 16536487450276, Int.negSucc 8354683150951, Int.ofNat 2762052757641, Int.negSucc 625410665453, Int.ofNat 97526979968,
    Int.negSucc 765885678, Int.negSucc 2843960259, Int.negSucc 8875555227, Int.ofNat 7039094668, Int.ofNat 2848010815, Int.negSucc 6043376916, Int.ofNat 1376921484, Int.ofNat 2636123404,
    Int.negSucc 1638155090, Int.negSucc 726472361, Int.ofNat 761149788, Int.ofNat 246005577, Int.negSucc 240062281, Int.negSucc 171159582, Int.ofNat 61640629, Int.ofNat 115470130,
    Int.negSucc 4642219, Int.negSucc 58208576, Int.negSucc 13696953, Int.ofNat 20243093, Int.ofNat 14603892, Int.negSucc 2100006, Int.negSucc 9225076, Int.negSucc 3785902,
    Int.ofNat 4103569, Int.ofNat 4187141, Int.negSucc 1184116, Int.negSucc 3002638, Int.ofNat 17494, Int.ofNat 1840795, Int.ofNat 260320, Int.negSucc 1083247,
    Int.negSucc 209619, Int.ofNat 659667, Int.ofNat 91508, Int.negSucc 434187, Int.ofNat 24546, Int.ofNat 270507, Int.negSucc 113068, Int.negSucc 92617,
    Int.ofNat 112663, Int.negSucc 32468, Int.negSucc 34898, Int.ofNat 38805, Int.negSucc 13966, Int.negSucc 2060, Int.ofNat 6899, Int.negSucc 4662,
    Int.ofNat 1736, Int.negSucc 275, Int.negSucc 214, Int.ofNat 194, Int.negSucc 110, Int.ofNat 45, Int.negSucc 15, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 62552043201861, Int.ofNat 132817418022887, Int.negSucc 151438193042746, Int.ofNat 166052437484935, Int.negSucc 155374301812183, Int.ofNat 108255356054938, Int.negSucc 38387386522097, Int.negSucc 22940486417290,
    Int.ofNat 51765433584039, Int.negSucc 48123674754474, Int.ofNat 29490579607124, Int.negSucc 12692364476724, Int.ofNat 3796414911881, Int.negSucc 761802488632, Int.ofNat 97571720510, Int.negSucc 1715162486,
    Int.negSucc 27162565, Int.negSucc 5537548591, Int.negSucc 2160435601, Int.ofNat 9864981815, Int.negSucc 5531489012, Int.negSucc 3839922088, Int.ofNat 6848135094, Int.negSucc 1846567897,
    Int.negSucc 3438901123, Int.ofNat 2830758364, Int.ofNat 803061761, Int.negSucc 1747569352, Int.ofNat 63564590, Int.ofNat 770880849, Int.negSucc 134962249, Int.negSucc 284123376,
    Int.ofNat 61627723, Int.ofNat 89188762, Int.negSucc 15843826, Int.negSucc 19443454, Int.ofNat 1403518, Int.negSucc 1528191, Int.ofNat 167817, Int.ofNat 5139997,
    Int.ofNat 851993, Int.negSucc 3980870, Int.negSucc 1358569, Int.ofNat 2361127, Int.ofNat 1218405, Int.negSucc 1276527, Int.negSucc 860476, Int.ofNat 699823,
    Int.ofNat 527894, Int.negSucc 409914, Int.negSucc 291798, Int.ofNat 269100, Int.ofNat 115961, Int.negSucc 192232, Int.ofNat 27596, Int.ofNat 97759,
    Int.negSucc 78030, Int.negSucc 2933, Int.ofNat 32953, Int.negSucc 22157, Int.ofNat 5969, Int.ofNat 3839, Int.negSucc 4162, Int.ofNat 2172,
    Int.negSucc 737, Int.ofNat 59, Int.ofNat 33, Int.negSucc 31, Int.ofNat 5, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 59217113449918, Int.negSucc 111627450338432, Int.ofNat 81867627073731, Int.negSucc 17557846330472, Int.negSucc 67921261947403, Int.ofNat 135627126382569, Int.negSucc 151817924619594, Int.ofNat 116545695464588,
    Int.negSucc 60215768804812, Int.ofNat 15465280278749, Int.ofNat 5010726597375, Int.negSucc 7729628561510, Int.ofNat 4338951066457, Int.negSucc 1501978771149, Int.ofNat 353597951263, Int.negSucc 60130219980,
    Int.ofNat 6937055653, Int.negSucc 5737922941, Int.ofNat 6317736960, Int.ofNat 2863265865, Int.negSucc 9437877119, Int.ofNat 4780463404, Int.ofNat 3887450413, Int.negSucc 5815376368,
    Int.ofNat 712217711, Int.ofNat 3102341863, Int.negSucc 1590256293, Int.negSucc 1019594705, Int.ofNat 948033778, Int.ofNat 245336503, Int.negSucc 362104364, Int.negSucc 69147991,
    Int.ofNat 94406182, Int.ofNat 34263187, Int.negSucc 7534224, Int.negSucc 17458799, Int.negSucc 10765702, Int.ofNat 6008295, Int.ofNat 9153889, Int.negSucc 407427,
    Int.negSucc 4563654, Int.negSucc 1228914, Int.ofNat 1443452, Int.ofNat 1196988, Int.ofNat 17521, Int.negSucc 840730, Int.negSucc 489901, Int.ofNat 605094,
    Int.ofNat 496311, Int.negSucc 493736, Int.negSucc 316037, Int.ofNat 409533, Int.ofNat 83307, Int.negSucc 281892, Int.ofNat 92142, Int.ofNat 114741,
    Int.negSucc 124241, Int.ofNat 14613, Int.ofNat 47021, Int.negSucc 39522, Int.ofNat 12024, Int.ofNat 6698, Int.negSucc 9165, Int.ofNat 5193,
    Int.negSucc 1573, Int.negSucc 190, Int.ofNat 506, Int.negSucc 372, Int.ofNat 185, Int.negSucc 75, Int.ofNat 25, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 45946342639070, Int.negSucc 92196239681722, Int.ofNat 88993293210238, Int.negSucc 73812940324660, Int.ofNat 42707129577075, Int.negSucc 2788261338219, Int.negSucc 30617445854736, Int.ofNat 45008041274669,
    Int.negSucc 39760597330848, Int.ofNat 24684954494816, Int.negSucc 10780235962452, Int.ofNat 3004128948990, Int.negSucc 329403023525, Int.negSucc 99410666241, Int.ofNat 52110229072, Int.negSucc 13732975770,
    Int.ofNat 2021313466, Int.negSucc 3098226934, Int.ofNat 8297186762, Int.negSucc 5626686215, Int.negSucc 3140458336, Int.ofNat 7314094724, Int.negSucc 3351318205, Int.negSucc 2635850823,
    Int.ofNat 3892385013, Int.negSucc 653417924, Int.negSucc 1869910596, Int.ofNat 1151195465, Int.ofNat 480075539, Int.negSucc 660722616, Int.negSucc 30096439, Int.ofNat 258662765,
    Int.negSucc 30300599, Int.negSucc 83306152, Int.ofNat 15804007, Int.ofNat 25276129, Int.negSucc 4524156, Int.negSucc 8196633, Int.ofNat 616468, Int.ofNat 3193205,
    Int.ofNat 290371, Int.negSucc 1613706, Int.negSucc 333918, Int.ofNat 1020177, Int.ofNat 174975, Int.negSucc 701631, Int.negSucc 9924, Int.ofNat 455324,
    Int.negSucc 86648, Int.negSucc 246195, Int.ofNat 104386, Int.ofNat 88974, Int.negSucc 80241, Int.negSucc 376, Int.ofNat 49515, Int.negSucc 26429,
    Int.negSucc 17729, Int.ofNat 18244, Int.negSucc 4615, Int.negSucc 3208, Int.ofNat 5691, Int.negSucc 2287, Int.negSucc 12, Int.ofNat 669,
    Int.negSucc 597, Int.ofNat 233, Int.negSucc 59, Int.negSucc 13, Int.ofNat 19, Int.negSucc 11, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 96909911020572, Int.negSucc 195393801199140, Int.ofNat 190212237391154, Int.negSucc 160305123962413, Int.ofNat 101779633404267, Int.negSucc 33152527357449, Int.negSucc 18475222784034, Int.ofNat 38334647972265,
    Int.negSucc 31943034770591, Int.ofNat 15859942011243, Int.negSucc 3450084485056, Int.negSucc 1510352477071, Int.ofNat 1759704454670, Int.negSucc 812103917071, Int.ofNat 220428572348, Int.negSucc 38684625936,
    Int.ofNat 2237117929, Int.ofNat 2654040663, Int.ofNat 3782484154, Int.negSucc 8340119290, Int.ofNat 3538045740, Int.ofNat 4329000037, Int.negSucc 5959565199, Int.ofNat 906824834,
    Int.ofNat 3351059122, Int.negSucc 2205634311, Int.negSucc 896284237, Int.ofNat 1386602551, Int.ofNat 31841671, Int.negSucc 565433547, Int.ofNat 54632080, Int.ofNat 184647951,
    Int.negSucc 8172303, Int.negSucc 52311991, Int.negSucc 9812010, Int.ofNat 9822795, Int.ofNat 7012581, Int.ofNat 2557376, Int.negSucc 1501064, Int.negSucc 4326196,
    Int.negSucc 1412849, Int.ofNat 3086531, Int.ofNat 2099313, Int.negSucc 1729575, Int.negSucc 1778123, Int.ofNat 917683, Int.ofNat 1218152, Int.negSucc 534953,
    Int.negSucc 722596, Int.ofNat 363764, Int.ofNat 370509, Int.negSucc 289616, Int.negSucc 137634, Int.ofNat 235033, Int.negSucc 18306, Int.negSucc 126352,
    Int.ofNat 77191, Int.ofNat 7060, Int.negSucc 39255, Int.ofNat 27449, Int.negSucc 4431, Int.negSucc 5551, Int.ofNat 5760, Int.negSucc 2991,
    Int.ofNat 758, Int.ofNat 68, Int.negSucc 223, Int.ofNat 145, Int.negSucc 67, Int.ofNat 25, Int.negSucc 7, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 171758470179145, Int.ofNat 327949441312696, Int.negSucc 257217379835572, Int.ofNat 102705827542215, Int.ofNat 99424770297542, Int.negSucc 252482614859931, Int.ofNat 280998262718745, Int.negSucc 196191327533206,
    Int.ofNat 76018736761513, Int.ofNat 7537409620051, Int.negSucc 34841273391380, Int.ofNat 27628059161197, Int.negSucc 13231878167503, Int.ofNat 4286034488879, Int.negSucc 964545550641, Int.ofNat 153383177293,
    Int.negSucc 14104106613, Int.ofNat 2690143513, Int.negSucc 3221525294, Int.negSucc 5602859621, Int.ofNat 10791418070, Int.negSucc 3037548473, Int.negSucc 7600960561, Int.ofNat 7409269745,
    Int.ofNat 1450855508, Int.negSucc 5567118720, Int.ofNat 1230655515, Int.ofNat 2666730268, Int.negSucc 1237089304, Int.negSucc 1014596251, Int.ofNat 636335785, Int.ofNat 363103478,
    Int.negSucc 229461734, Int.negSucc 131392797, Int.ofNat 53661082, Int.ofNat 42060317, Int.ofNat 902566, Int.negSucc 6612983, Int.negSucc 9451816, Int.negSucc 4719081,
    Int.ofNat 6052183, Int.ofNat 6044736, Int.negSucc 2293333, Int.negSucc 4408601, Int.ofNat 333355, Int.ofNat 2671071, Int.ofNat 334577, Int.negSucc 1552470,
    Int.negSucc 384111, Int.ofNat 956528, Int.ofNat 207718, Int.negSucc 651974, Int.ofNat 25441, Int.ofNat 419118, Int.negSucc 193201, Int.negSucc 150825,
    Int.ofNat 184824, Int.negSucc 44006, Int.negSucc 54927, Int.ofNat 60046, Int.negSucc 21733, Int.negSucc 4899, Int.ofNat 10974, Int.negSucc 7194,
    Int.ofNat 2551, Int.negSucc 237, Int.negSucc 392, Int.ofNat 335, Int.negSucc 174, Int.ofNat 70, Int.negSucc 23, Int.ofNat 6,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 66919743025225, Int.ofNat 144247367353123, Int.negSucc 170366920371173, Int.ofNat 193544642777861, Int.negSucc 184706056810519, Int.ofNat 126816168097341, Int.negSucc 36901983893310, Int.negSucc 42612477312642,
    Int.ofNat 78540981730470, Int.negSucc 70699844196998, Int.ofNat 43068600449903, Int.negSucc 18692650057670, Int.ofNat 5732067687597, Int.negSucc 1204688593894, Int.ofNat 164411859460, Int.negSucc 4061563880,
    Int.negSucc 8168269131, Int.ofNat 6168769585, Int.negSucc 10135662091, Int.ofNat 7697580928, Int.ofNat 4472963284, Int.negSucc 12481994019, Int.ofNat 6875134367, Int.ofNat 5014320060,
    Int.negSucc 8635835815, Int.ofNat 1397715019, Int.ofNat 4892255079, Int.negSucc 2757770087, Int.negSucc 1737560357, Int.ofNat 1812950922, Int.ofNat 419831657, Int.negSucc 812322356,
    Int.negSucc 82692150, Int.ofNat 278907043, Int.ofNat 28819957, Int.negSucc 68385153, Int.negSucc 17361023, Int.ofNat 3061135, Int.ofNat 7912788, Int.ofNat 10125404,
    Int.negSucc 1452644, Int.negSucc 8683599, Int.negSucc 1160456, Int.ofNat 5136866, Int.ofNat 1532035, Int.negSucc 2593449, Int.negSucc 1186051, Int.ofNat 1254183,
    Int.ofNat 789162, Int.negSucc 673843, Int.negSucc 500811, Int.ofNat 473882, Int.ofNat 246814, Int.negSucc 374789, Int.ofNat 11680, Int.ofNat 197525,
    Int.negSucc 129719, Int.negSucc 10698, Int.ofNat 65373, Int.negSucc 40483, Int.ofNat 6914, Int.ofNat 7987, Int.negSucc 7969, Int.ofNat 3739,
    Int.negSucc 1005, Int.ofNat 1, Int.ofNat 126, Int.negSucc 62, Int.ofNat 12, Int.ofNat 3, Int.negSucc 4, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p3 : List (List Int) := [
  [
    Int.ofNat 173086168040028, Int.negSucc 333062300545472, Int.ofNat 268038224883634, Int.negSucc 117279242804661, Int.negSucc 89703604473841, Int.ofNat 258178296595504, Int.negSucc 305891315312884, Int.ofNat 233104484926461,
    Int.negSucc 112022413791821, Int.ofNat 18063109239246, Int.ofNat 21268426839659, Int.negSucc 22318138744343, Int.ofNat 11753847537674, Int.negSucc 4015572664583, Int.ofNat 942013255137, Int.negSucc 159386304854,
    Int.ofNat 17092502439, Int.negSucc 658715979, Int.negSucc 1703515783, Int.ofNat 10490568320, Int.negSucc 12310624056, Int.negSucc 9412826, Int.ofNat 12194182787, Int.negSucc 8984427898,
    Int.negSucc 3888788326, Int.ofNat 8420995952, Int.negSucc 1231388060, Int.negSucc 4447803582, Int.ofNat 1963598069, Int.ofNat 1692853728, Int.negSucc 1155517398, Int.negSucc 554221749,
    Int.ofNat 451819254, Int.ofNat 194877750, Int.negSucc 120518249, Int.negSucc 80498457, Int.ofNat 11261884, Int.ofNat 33039377, Int.ofNat 11119784, Int.negSucc 10858102,
    Int.negSucc 9308337, Int.ofNat 1915922, Int.ofNat 4412236, Int.ofNat 709759, Int.negSucc 1240061, Int.negSucc 1125085, Int.negSucc 119948, Int.ofNat 1060358,
    Int.ofNat 403973, Int.negSucc 938351, Int.negSucc 226033, Int.ofNat 753077, Int.negSucc 54745, Int.negSucc 463020, Int.ofNat 233841, Int.ofNat 138837,
    Int.negSucc 209865, Int.ofNat 61086, Int.ofNat 60701, Int.negSucc 68313, Int.ofNat 26083, Int.ofNat 5866, Int.negSucc 13688, Int.ofNat 8817,
    Int.negSucc 3058, Int.ofNat 78, Int.ofNat 666, Int.negSucc 536, Int.ofNat 278, Int.negSucc 114, Int.ofNat 39, Int.negSucc 11,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10216892998905, Int.negSucc 32412119730488, Int.ofNat 71106688644727, Int.negSucc 130036576466549, Int.ofNat 176618349608782, Int.negSucc 171052918316114, Int.ofNat 106330407611825, Int.negSucc 19336961263987,
    Int.negSucc 42227097469365, Int.ofNat 58698671382834, Int.negSucc 43999250683807, Int.ofNat 22520153736087, Int.negSucc 8222390948417, Int.ofNat 2149364545941, Int.negSucc 398444500914, Int.ofNat 42658609519,
    Int.ofNat 6990825212, Int.negSucc 8822951664, Int.ofNat 9329842614, Int.negSucc 4996817021, Int.negSucc 6062117844, Int.ofNat 12508115528, Int.negSucc 6240062522, Int.negSucc 5888147172,
    Int.ofNat 9463335053, Int.negSucc 1388120355, Int.negSucc 5834968710, Int.ofNat 3381740684, Int.ofNat 2167688817, Int.negSucc 2414689000, Int.negSucc 501064844, Int.ofNat 1167398863,
    Int.ofNat 70238962, Int.negSucc 446440430, Int.negSucc 24086292, Int.ofNat 141508611, Int.ofNat 27360563, Int.negSucc 34951455, Int.negSucc 20522778, Int.ofNat 3816188,
    Int.ofNat 10427868, Int.ofNat 2668597, Int.negSucc 3646482, Int.negSucc 2558525, Int.ofNat 455695, Int.ofNat 1536700, Int.ofNat 652033, Int.negSucc 929060,
    Int.negSucc 784417, Int.ofNat 685808, Int.ofNat 531775, Int.negSucc 570834, Int.negSucc 181758, Int.ofNat 430352, Int.negSucc 94815, Int.negSucc 199957,
    Int.ofNat 165554, Int.negSucc 6644, Int.negSucc 67408, Int.ofNat 51472, Int.negSucc 12146, Int.negSucc 8574, Int.ofNat 10092, Int.negSucc 5318,
    Int.ofNat 1468, Int.ofNat 64, Int.negSucc 320, Int.ofNat 203, Int.negSucc 84, Int.ofNat 26, Int.negSucc 6, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 104262505896179, Int.ofNat 203060886912220, Int.negSucc 171197757116105, Int.ofNat 90185667216798, Int.ofNat 29014328150858, Int.negSucc 135865034607835, Int.ofNat 179723448692455, Int.negSucc 151820148200934,
    Int.ofNat 86860540039999, Int.negSucc 28642694402970, Int.negSucc 1559750630348, Int.ofNat 8263369590958, Int.negSucc 5341956310871, Int.ofNat 2000818807537, Int.negSucc 499122055283, Int.ofNat 91683748008,
    Int.negSucc 11823312923, Int.ofNat 54930630, Int.ofNat 2442972357, Int.negSucc 8162190162, Int.ofNat 8809452113, Int.ofNat 363944812, Int.negSucc 9255871107, Int.ofNat 6894882985,
    Int.ofNat 2777501230, Int.negSucc 6592633925, Int.ofNat 1373057208, Int.ofNat 3383415307, Int.negSucc 1898937718, Int.negSucc 1151850210, Int.ofNat 1115953955, Int.ofNat 290392522,
    Int.negSucc 450206880, Int.negSucc 75311446, Int.ofNat 135716236, Int.ofNat 34144553, Int.negSucc 28399391, Int.negSucc 19354618, Int.ofNat 1480050, Int.ofNat 8743083,
    Int.ofNat 2125877, Int.negSucc 2460981, Int.negSucc 1172455, Int.negSucc 209586, Int.ofNat 267062, Int.ofNat 938347, Int.ofNat 46082, Int.negSucc 890646,
    Int.negSucc 52844, Int.ofNat 631635, Int.negSucc 18626, Int.negSucc 394721, Int.ofNat 104760, Int.ofNat 214360, Int.negSucc 157537, Int.negSucc 57775,
    Int.ofNat 120781, Int.negSucc 41411, Int.negSucc 29903, Int.ofNat 40706, Int.negSucc 17542, Int.negSucc 2487, Int.ofNat 8069, Int.negSucc 5641,
    Int.ofNat 2079, Int.negSucc 132, Int.negSucc 411, Int.ofNat 353, Int.negSucc 191, Int.ofNat 81, Int.negSucc 28, Int.ofNat 8,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9039379901108, Int.negSucc 10416404282007, Int.negSucc 16619412020305, Int.ofNat 62954569110724, Int.negSucc 108204038763909, Int.ofNat 121549027593400, Int.negSucc 90942455265010, Int.ofNat 36171011423803,
    Int.ofNat 9847002350149, Int.negSucc 28828805263439, Int.ofNat 25366413362163, Int.negSucc 14192181830901, Int.ofNat 5556149378884, Int.negSucc 1548935277609, Int.ofNat 306583101672, Int.negSucc 37433833467,
    Int.negSucc 3774731758, Int.ofNat 6083595052, Int.negSucc 5422380880, Int.ofNat 2558489728, Int.ofNat 3841786725, Int.negSucc 7862617543, Int.ofNat 4161274185, Int.ofNat 3774956796,
    Int.negSucc 6499627078, Int.ofNat 1130945815, Int.ofNat 4110001021, Int.negSucc 2548105702, Int.negSucc 1554437811, Int.ofNat 1867582121, Int.ofNat 356067872, Int.negSucc 946874936,
    Int.negSucc 40392600, Int.ofNat 391160302, Int.ofNat 10026088, Int.negSucc 141392388, Int.negSucc 17202348, Int.ofNat 45182485, Int.ofNat 14837615, Int.negSucc 11805121,
    Int.negSucc 8028440, Int.ofNat 1562004, Int.ofNat 2880018, Int.ofNat 934569, Int.negSucc 426733, Int.negSucc 1190678, Int.negSucc 297101, Int.ofNat 946742,
    Int.ofNat 284830, Int.negSucc 659153, Int.negSucc 118054, Int.ofNat 444201, Int.negSucc 16822, Int.negSucc 279483, Int.ofNat 111411, Int.ofNat 105778,
    Int.negSucc 118667, Int.ofNat 23575, Int.ofNat 40459, Int.negSucc 38508, Int.ofNat 12557, Int.ofNat 3972, Int.negSucc 7138, Int.ofNat 4302,
    Int.negSucc 1456, Int.ofNat 110, Int.ofNat 209, Int.negSucc 166, Int.ofNat 80, Int.negSucc 29, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 49312954350850, Int.negSucc 97369059385371, Int.ofNat 86267500324511, Int.negSucc 53299786861599, Int.ofNat 88833843074, Int.ofNat 52917764520058, Int.negSucc 81333038151181, Int.ofNat 76488635658435,
    Int.negSucc 50212142499128, Int.ofNat 22216626864893, Int.negSucc 4851148070301, Int.negSucc 1307099611629, Int.ofNat 1647625184658, Int.negSucc 733749229127, Int.ofNat 200601046251, Int.negSucc 40501309083,
    Int.ofNat 6083594860, Int.ofNat 36231397, Int.negSucc 1413583522, Int.ofNat 4202034236, Int.negSucc 4578733979, Int.negSucc 58224777, Int.ofNat 4749675853, Int.negSucc 3778573949,
    Int.negSucc 1198744198, Int.ofNat 3518331741, Int.negSucc 1029262329, Int.negSucc 1711632903, Int.ofNat 1233935096, Int.ofNat 494026223, Int.negSucc 726647208, Int.negSucc 55478838,
    Int.ofNat 310059577, Int.negSucc 26406978, Int.negSucc 108065469, Int.ofNat 20684000, Int.ofNat 32759408, Int.negSucc 9821699, Int.negSucc 8952917, Int.ofNat 4628654,
    Int.ofNat 2182046, Int.negSucc 2469545, Int.negSucc 356117, Int.ofNat 1320212, Int.negSucc 78333, Int.negSucc 576708, Int.ofNat 77213, Int.ofNat 159607,
    Int.ofNat 37889, Int.negSucc 42453, Int.negSucc 98028, Int.ofNat 90529, Int.ofNat 56359, Int.negSucc 118447, Int.ofNat 21266, Int.ofNat 63746,
    Int.negSucc 52349, Int.ofNat 4109, Int.ofNat 24335, Int.negSucc 20444, Int.ofNat 5332, Int.ofNat 3742, Int.negSucc 5076, Int.ofNat 2896,
    Int.negSucc 831, Int.negSucc 136, Int.ofNat 328, Int.negSucc 237, Int.ofNat 121, Int.negSucc 49, Int.ofNat 17, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9807958795717, Int.ofNat 15818940885955, Int.negSucc 1350476768744, Int.negSucc 25636584525414, Int.ofNat 55163390452255, Int.negSucc 69312464210528, Int.ofNat 58510427364079, Int.negSucc 30892708463846,
    Int.ofNat 4142179849825, Int.ofNat 9805400816865, Int.negSucc 11165235973144, Int.ofNat 6924865944169, Int.negSucc 2897658072922, Int.ofNat 851492149199, Int.negSucc 176719835640, Int.ofNat 23515131300,
    Int.ofNat 1299024134, Int.negSucc 2902920727, Int.ofNat 2256770430, Int.negSucc 1084611430, Int.negSucc 1626709150, Int.ofNat 3651247633, Int.negSucc 2117768273, Int.negSucc 1773878128,
    Int.ofNat 3267899303, Int.negSucc 586666574, Int.negSucc 2126365535, Int.ofNat 1300753356, Int.ofNat 859043962, Int.negSucc 981304249, Int.negSucc 233312352, Int.ofNat 521241129,
    Int.ofNat 43729954, Int.negSucc 228046559, Int.negSucc 8648768, Int.ofNat 86179304, Int.ofNat 5081333, Int.negSucc 27101188, Int.negSucc 3654162, Int.ofNat 5665947,
    Int.ofNat 1960261, Int.ofNat 594250, Int.negSucc 879255, Int.negSucc 1542868, Int.ofNat 433363, Int.ofNat 1061204, Int.negSucc 237124, Int.negSucc 498520,
    Int.ofNat 59140, Int.ofNat 205697, Int.ofNat 82734, Int.negSucc 145514, Int.negSucc 87216, Int.ofNat 148136, Int.negSucc 11972, Int.negSucc 90269,
    Int.ofNat 68934, Int.ofNat 2434, Int.negSucc 35049, Int.ofNat 25012, Int.negSucc 5250, Int.negSucc 5174, Int.ofNat 5791, Int.negSucc 3028,
    Int.ofNat 804, Int.ofNat 115, Int.negSucc 264, Int.ofNat 175, Int.negSucc 81, Int.ofNat 30, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21604428147310, Int.ofNat 43460909988953, Int.negSucc 41115656442452, Int.ofNat 30365846769883, Int.negSucc 9805953722238, Int.negSucc 14008123594265, Int.ofNat 30618696863281, Int.negSucc 33766770330880,
    Int.ofNat 25694536065406, Int.negSucc 13999572387686, Int.ofNat 5131648194514, Int.negSucc 913229642179, Int.negSucc 193765651981, Int.ofNat 187216545728, Int.negSucc 63756987525, Int.ofNat 14985751840,
    Int.negSucc 2625029928, Int.negSucc 47594810, Int.ofNat 542130068, Int.negSucc 1601957386, Int.ofNat 1865998501, Int.negSucc 92739614, Int.negSucc 1857065049, Int.ofNat 1619396822,
    Int.ofNat 363181263, Int.negSucc 1469343470, Int.ofNat 554350999, Int.ofNat 696935568, Int.negSucc 617761633, Int.negSucc 179539955, Int.ofNat 379213951, Int.negSucc 7426036,
    Int.negSucc 179074875, Int.ofNat 39615058, Int.ofNat 73140227, Int.negSucc 29991658, Int.negSucc 26982695, Int.ofNat 16597403, Int.ofNat 8973542, Int.negSucc 7405541,
    Int.negSucc 2694930, Int.ofNat 2460358, Int.ofNat 903554, Int.negSucc 349614, Int.negSucc 590838, Int.negSucc 207932, Int.ofNat 563313, Int.ofNat 104494,
    Int.negSucc 447880, Int.ofNat 105967, Int.ofNat 246817, Int.negSucc 176421, Int.negSucc 64769, Int.ofNat 118329, Int.negSucc 29751, Int.negSucc 36908,
    Int.ofNat 38172, Int.negSucc 7157, Int.negSucc 11587, Int.ofNat 10889, Int.negSucc 3651, Int.negSucc 1281, Int.ofNat 2237, Int.negSucc 1371,
    Int.ofNat 431, Int.ofNat 32, Int.negSucc 139, Int.ofNat 105, Int.negSucc 55, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8862103390958, Int.negSucc 16134180667892, Int.ofNat 9047840980700, Int.ofNat 6089672837856, Int.negSucc 25150655813044, Int.ofNat 38051650618578, Int.negSucc 37388919398624, Int.ofNat 25109572846742,
    Int.negSucc 10035068278199, Int.negSucc 95458388521, Int.ofNat 3492897847135, Int.negSucc 2865309931663, Int.ofNat 1373162883886, Int.negSucc 442090244465, Int.ofNat 98655185980, Int.negSucc 14636378249,
    Int.ofNat 14164633, Int.ofNat 1118942343, Int.negSucc 672787868, Int.ofNat 387003544, Int.ofNat 473865964, Int.negSucc 1368532498, Int.ofNat 887335425, Int.ofNat 706090794,
    Int.negSucc 1339263397, Int.ofNat 187644203, Int.ofNat 922337613, Int.negSucc 492062046, Int.negSucc 419416605, Int.ofNat 392028271, Int.ofNat 143377320, Int.negSucc 216286561,
    Int.negSucc 40004994, Int.ofNat 94954018, Int.ofNat 9050455, Int.negSucc 33189484, Int.negSucc 910806, Int.ofNat 7748090, Int.negSucc 655891, Int.ofNat 141837,
    Int.ofNat 507678, Int.negSucc 1218972, Int.negSucc 250328, Int.ofNat 544257, Int.ofNat 283291, Int.ofNat 17574, Int.negSucc 464873, Int.negSucc 126083,
    Int.ofNat 539661, Int.negSucc 11490, Int.negSucc 417755, Int.ofNat 158948, Int.ofNat 194105, Int.negSucc 195131, Int.negSucc 4699, Int.ofNat 112280,
    Int.negSucc 66917, Int.negSucc 8567, Int.ofNat 35573, Int.negSucc 22736, Int.ofNat 3485, Int.ofNat 5276, Int.negSucc 5263, Int.ofNat 2581,
    Int.negSucc 612, Int.negSucc 154, Int.ofNat 256, Int.negSucc 164, Int.ofNat 76, Int.negSucc 28, Int.ofNat 9, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p4 : List (List Int) := [
  [
    Int.ofNat 7498975071005, Int.negSucc 15617638291375, Int.ofNat 16726056234539, Int.negSucc 16356077870095, Int.ofNat 12537324982065, Int.negSucc 5226550997235, Int.negSucc 2910531836875, Int.ofNat 8269783029052,
    Int.negSucc 9146472140346, Int.ofNat 6736971353496, Int.negSucc 3561450081753, Int.ofNat 1343107996598, Int.negSucc 341373704275, Int.ofNat 50068316024, Int.negSucc 767746345, Int.negSucc 2206648017,
    Int.ofNat 840701536, Int.ofNat 2955756, Int.negSucc 179468049, Int.ofNat 459275815, Int.negSucc 608236817, Int.ofNat 119582883, Int.ofNat 567398677, Int.negSucc 614934570,
    Int.negSucc 52052320, Int.ofNat 558973678, Int.negSucc 269905987, Int.negSucc 280527656, Int.ofNat 290670999, Int.ofNat 78626262, Int.negSucc 188722434, Int.ofNat 1338595,
    Int.ofNat 94420961, Int.negSucc 16021447, Int.negSucc 39689848, Int.ofNat 11314085, Int.ofNat 14512270, Int.negSucc 5256756, Int.negSucc 4804639, Int.ofNat 1722232,
    Int.ofNat 1771523, Int.negSucc 399761, Int.negSucc 1021700, Int.ofNat 275019, Int.ofNat 710461, Int.negSucc 480976, Int.negSucc 352760, Int.ofNat 529282,
    Int.ofNat 26738, Int.negSucc 353656, Int.ofNat 145363, Int.ofNat 123014, Int.negSucc 153951, Int.ofNat 21410, Int.ofNat 70222, Int.negSucc 51922,
    Int.ofNat 2647, Int.ofNat 20028, Int.negSucc 15384, Int.ofNat 3674, Int.ofNat 2371, Int.negSucc 2874, Int.ofNat 1462, Int.negSucc 361,
    Int.negSucc 57, Int.ofNat 106, Int.negSucc 59, Int.ofNat 20, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6708063810160, Int.ofNat 13017425350788, Int.negSucc 10384873388778, Int.ofNat 3383596300246, Int.ofNat 7027570782871, Int.negSucc 16209549314000, Int.ofNat 19480292276166, Int.negSucc 16059746050021,
    Int.ofNat 9265453350006, Int.negSucc 3277326036859, Int.ofNat 116846697440, Int.ofNat 677411384943, Int.negSucc 471496577485, Int.ofNat 180585750912, Int.negSucc 45078050554, Int.ofNat 7592629852,
    Int.negSucc 345199911, Int.negSucc 383353646, Int.ofNat 127897908, Int.negSucc 106219803, Int.negSucc 69166011, Int.ofNat 419577677, Int.negSucc 325611099, Int.negSucc 237765318,
    Int.ofNat 478128856, Int.negSucc 47627291, Int.negSucc 354271092, Int.ofNat 168070537, Int.ofNat 173307870, Int.negSucc 142663761, Int.negSucc 60603556, Int.ofNat 74982878,
    Int.ofNat 17477125, Int.negSucc 25521679, Int.negSucc 6556373, Int.ofNat 3395707, Int.ofNat 3658303, Int.ofNat 2356272, Int.negSucc 1638222, Int.negSucc 2074835,
    Int.negSucc 22577, Int.ofNat 867353, Int.ofNat 1016219, Int.negSucc 267937, Int.negSucc 1315058, Int.ofNat 238847, Int.ofNat 1081818, Int.negSucc 359933,
    Int.negSucc 618738, Int.ofNat 382515, Int.ofNat 225159, Int.negSucc 290289, Int.negSucc 11359, Int.ofNat 153158, Int.negSucc 59857, Int.negSucc 40697,
    Int.ofNat 48501, Int.negSucc 11018, Int.negSucc 13078, Int.ofNat 12754, Int.negSucc 4074, Int.negSucc 1436, Int.ofNat 2360, Int.negSucc 1359,
    Int.ofNat 395, Int.ofNat 38, Int.negSucc 122, Int.ofNat 86, Int.negSucc 42, Int.ofNat 16, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 111269519101, Int.ofNat 637693230799, Int.negSucc 2297784323606, Int.ofNat 5487280850840, Int.negSucc 8969470814960, Int.ofNat 10457858884473, Int.negSucc 8715951080892, Int.ofNat 4799533189436,
    Int.negSucc 1026760511593, Int.negSucc 1016320848819, Int.ofNat 1339176876236, Int.negSucc 861487826852, Int.ofNat 366497898606, Int.negSucc 108622763758, Int.ofNat 22503930578, Int.negSucc 2945152591,
    Int.negSucc 23952185, Int.ofNat 49655268, Int.ofNat 83131674, Int.negSucc 98430239, Int.ofNat 141873648, Int.negSucc 97910414, Int.negSucc 108798133, Int.ofNat 235806910,
    Int.negSucc 45663870, Int.negSucc 217096166, Int.ofNat 145234588, Int.ofNat 118819514, Int.negSucc 146667966, Int.negSucc 35448892, Int.ofNat 93423763, Int.ofNat 2915075,
    Int.negSucc 40458642, Int.negSucc 2651273, Int.ofNat 10947709, Int.ofNat 7585595, Int.negSucc 576281, Int.negSucc 7527220, Int.negSucc 1313853, Int.ofNat 4266615,
    Int.ofNat 1141694, Int.negSucc 1212478, Int.negSucc 991798, Int.negSucc 319544, Int.ofNat 1010996, Int.ofNat 567376, Int.negSucc 942926, Int.negSucc 257383,
    Int.ofNat 710243, Int.negSucc 43380, Int.negSucc 413892, Int.ofNat 161210, Int.ofNat 161113, Int.negSucc 146927, Int.negSucc 7641, Int.ofNat 73488,
    Int.negSucc 38802, Int.negSucc 7779, Int.ofNat 20572, Int.negSucc 11228, Int.ofNat 744, Int.ofNat 3136, Int.negSucc 2583, Int.ofNat 1090,
    Int.negSucc 172, Int.negSucc 123, Int.ofNat 130, Int.negSucc 74, Int.ofNat 31, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2658102624671, Int.negSucc 5386456640388, Int.ofNat 5242663824492, Int.negSucc 4175439388321, Int.ofNat 1893715406981, Int.ofNat 978270907072, Int.negSucc 3223128349486, Int.ofNat 3949026001529,
    Int.negSucc 3234052680607, Int.ofNat 1906269460909, Int.negSucc 790376413343, Int.ofNat 200966097620, Int.negSucc 10823860994, Int.negSucc 13376195227, Int.ofNat 5827642252, Int.negSucc 1388690039,
    Int.ofNat 127820957, Int.ofNat 99696553, Int.negSucc 29608455, Int.ofNat 21089887, Int.negSucc 10043523, Int.negSucc 77173991, Int.ofNat 90456378, Int.ofNat 34843058,
    Int.negSucc 127284513, Int.ofNat 34953224, Int.ofNat 99924097, Int.negSucc 72586980, Int.negSucc 42105412, Int.ofNat 60868566, Int.ofNat 4360111, Int.negSucc 26944146,
    Int.ofNat 496353, Int.ofNat 2393679, Int.ofNat 7095242, Int.ofNat 5457591, Int.negSucc 10209710, Int.negSucc 4707923, Int.ofNat 7386655, Int.ofNat 2754508,
    Int.negSucc 3290794, Int.negSucc 1844344, Int.ofNat 807802, Int.ofNat 1563042, Int.negSucc 85483, Int.negSucc 1267820, Int.ofNat 172724, Int.ofNat 826249,
    Int.negSucc 305531, Int.negSucc 395390, Int.ofNat 277832, Int.ofNat 103302, Int.negSucc 168853, Int.ofNat 27564, Int.ofNat 61934, Int.negSucc 43669,
    Int.negSucc 880, Int.ofNat 16834, Int.negSucc 10217, Int.ofNat 1021, Int.ofNat 2468, Int.negSucc 1988, Int.ofNat 739, Int.negSucc 42,
    Int.negSucc 130, Int.ofNat 97, Int.negSucc 43, Int.ofNat 13, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1504716798094, Int.ofNat 2913045525328, Int.negSucc 2229881045506, Int.ofNat 375619070449, Int.ofNat 2384645382459, Int.negSucc 4782426656433, Int.ofNat 5550965764273, Int.negSucc 4503257200243,
    Int.ofNat 2569524481000, Int.negSucc 896995520970, Int.ofNat 24961071231, Int.ofNat 189838001759, Int.negSucc 130635366268, Int.ofNat 49789151058, Int.negSucc 12349858755, Int.ofNat 2045341352,
    Int.negSucc 110142590, Int.negSucc 46580136, Int.negSucc 32507514, Int.ofNat 16265040, Int.negSucc 13517379, Int.ofNat 43382336, Int.negSucc 4985340, Int.negSucc 70288310,
    Int.ofNat 38833483, Int.ofNat 68325324, Int.negSucc 63564334, Int.negSucc 39088566, Int.ofNat 63138698, Int.ofNat 6438763, Int.negSucc 37891248, Int.ofNat 2714561,
    Int.ofNat 10576365, Int.ofNat 6132556, Int.ofNat 2983068, Int.negSucc 13680110, Int.negSucc 5107288, Int.ofNat 12834464, Int.ofNat 3705334, Int.negSucc 7872646,
    Int.negSucc 2678825, Int.ofNat 3737026, Int.ofNat 2189356, Int.negSucc 1770563, Int.negSucc 1640576, Int.ofNat 1112477, Int.ofNat 960713, Int.negSucc 793151,
    Int.negSucc 385646, Int.ofNat 491469, Int.ofNat 53713, Int.negSucc 241614, Int.ofNat 62108, Int.ofNat 81902, Int.negSucc 60030, Int.negSucc 6140,
    Int.ofNat 26074, Int.negSucc 11588, Int.negSucc 2799, Int.ofNat 5648, Int.negSucc 2681, Int.ofNat 44, Int.ofNat 744, Int.negSucc 538,
    Int.ofNat 201, Int.negSucc 21, Int.negSucc 27, Int.ofNat 24, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 92924194312, Int.negSucc 107523189898, Int.negSucc 281150993894, Int.ofNat 1153289491332, Int.negSucc 2248549749528, Int.ofNat 2923056859299, Int.negSucc 2716087683876, Int.ofNat 1780994603448,
    Int.negSucc 710465943746, Int.ofNat 7585031794, Int.ofNat 227270175018, Int.negSucc 187981525910, Int.ofNat 90059117873, Int.negSucc 28947606165, Int.ofNat 6418710704, Int.negSucc 945854250,
    Int.ofNat 46118136, Int.negSucc 3264677, Int.ofNat 22897099, Int.negSucc 7098273, Int.ofNat 5048716, Int.negSucc 10015900, Int.negSucc 5395529, Int.ofNat 18655473,
    Int.ofNat 8194858, Int.negSucc 24197548, Int.negSucc 10250497, Int.ofNat 32147517, Int.negSucc 2690469, Int.negSucc 27266887, Int.ofNat 11987599, Int.ofNat 11169960,
    Int.negSucc 4864796, Int.ofNat 1109759, Int.negSucc 7339279, Int.negSucc 4331329, Int.ofNat 12456251, Int.ofNat 3247393, Int.negSucc 10453979, Int.negSucc 2152944,
    Int.ofNat 6585557, Int.ofNat 1679579, Int.negSucc 3870504, Int.negSucc 1195170, Int.ofNat 2392925, Int.ofNat 570654, Int.negSucc 1449971, Int.negSucc 69359,
    Int.ofNat 755952, Int.negSucc 160696, Int.negSucc 308471, Int.ofNat 176903, Int.ofNat 75623, Int.negSucc 105860, Int.ofNat 13602, Int.ofNat 36350,
    Int.negSucc 24289, Int.negSucc 241, Int.ofNat 8992, Int.negSucc 5680, Int.ofNat 879, Int.ofNat 1130, Int.negSucc 1067, Int.ofNat 484,
    Int.negSucc 98, Int.negSucc 35, Int.ofNat 46, Int.negSucc 27, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 366671506993, Int.negSucc 755970816895, Int.ofNat 812034810066, Int.negSucc 848618399757, Int.ofNat 772725099917, Int.negSucc 527474331303, Int.ofNat 174471466821, Int.ofNat 133252982083,
    Int.negSucc 275844741696, Int.ofNat 253905679041, Int.negSucc 156439094955, Int.ofNat 68761453898, Int.negSucc 21550306586, Int.ofNat 4697353106, Int.negSucc 672408998, Int.ofNat 37470836,
    Int.ofNat 651941, Int.ofNat 12614009, Int.negSucc 3304877, Int.ofNat 589257, Int.negSucc 1524637, Int.negSucc 1805761, Int.ofNat 5924120, Int.negSucc 466889,
    Int.negSucc 4387503, Int.negSucc 6945891, Int.ofNat 9906155, Int.ofNat 5398895, Int.negSucc 15184791, Int.ofNat 5053846, Int.ofNat 9831215, Int.negSucc 6795113,
    Int.negSucc 428441, Int.negSucc 1705620, Int.negSucc 4052989, Int.ofNat 9339285, Int.ofNat 3678037, Int.negSucc 10739493, Int.negSucc 2191725, Int.ofNat 8384351,
    Int.ofNat 1187788, Int.negSucc 5625483, Int.negSucc 472502, Int.ofNat 3533966, Int.negSucc 116963, Int.negSucc 1987652, Int.ofNat 441413, Int.ofNat 906511,
    Int.negSucc 460522, Int.negSucc 288851, Int.ofNat 307392, Int.ofNat 20673, Int.negSucc 138587, Int.ofNat 49481, Int.ofNat 32435, Int.negSucc 35631,
    Int.ofNat 7086, Int.ofNat 8701, Int.negSucc 7834, Int.ofNat 2285, Int.ofNat 842, Int.negSucc 1247, Int.ofNat 673, Int.negSucc 185,
    Int.negSucc 15, Int.ofNat 49, Int.negSucc 32, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 270520431713, Int.ofNat 536292771992, Int.negSucc 468472708038, Int.ofNat 248015823427, Int.ofNat 117942875255, Int.negSucc 484532301308, Int.ofNat 673983566920, Int.negSucc 620468438936,
    Int.ofNat 409538107076, Int.negSucc 187610171616, Int.ofNat 47878743101, Int.ofNat 4609015756, Int.negSucc 10510336174, Int.ofNat 5005311118, Int.negSucc 1380202989, Int.ofNat 250407527,
    Int.negSucc 16843162, Int.negSucc 5082743, Int.negSucc 5045546, Int.ofNat 2855695, Int.negSucc 1059648, Int.ofNat 5619156, Int.negSucc 5182067, Int.negSucc 4812314,
    Int.ofNat 4062835, Int.ofNat 3033792, Int.ofNat 1244657, Int.negSucc 6890681, Int.ofNat 1997238, Int.ofNat 8066858, Int.negSucc 6577987, Int.negSucc 3323313,
    Int.ofNat 3363830, Int.negSucc 1574944, Int.ofNat 3879609, Int.ofNat 2979633, Int.negSucc 8309333, Int.negSucc 2087511, Int.ofNat 8603841, Int.ofNat 755168,
    Int.negSucc 6792231, Int.ofNat 327056, Int.ofNat 4505242, Int.negSucc 961658, Int.negSucc 2445920, Int.ofNat 1075877, Int.ofNat 987922, Int.negSucc 815009,
    Int.negSucc 219261, Int.ofNat 446060, Int.negSucc 57056, Int.negSucc 165231, Int.ofNat 89693, Int.ofNat 25028, Int.negSucc 45983, Int.ofNat 14169,
    Int.ofNat 8385, Int.negSucc 9601, Int.ofNat 3206, Int.ofNat 818, Int.negSucc 1432, Int.ofNat 755, Int.negSucc 176, Int.negSucc 42,
    Int.ofNat 63, Int.negSucc 35, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p5 : List (List Int) := [
  [
    Int.ofNat 104766834799, Int.negSucc 201286336128, Int.ofNat 137353696616, Int.ofNat 39538857318, Int.negSucc 300940677829, Int.ofNat 519897539952, Int.negSucc 573927807665, Int.ofNat 451137168072,
    Int.negSucc 248954292894, Int.ofNat 81115967130, Int.ofNat 2908864867, Int.negSucc 21318509491, Int.ofNat 13775034441, Int.negSucc 5131188695, Int.ofNat 1257471003, Int.negSucc 207848417,
    Int.ofNat 15133295, Int.ofNat 292941, Int.ofNat 4431231, Int.negSucc 2006880, Int.negSucc 216896, Int.negSucc 2997207, Int.ofNat 436592, Int.ofNat 5589527,
    Int.negSucc 3201379, Int.negSucc 1107296, Int.ofNat 1914776, Int.negSucc 788861, Int.ofNat 1767714, Int.negSucc 2597291, Int.negSucc 2404646, Int.ofNat 4193183,
    Int.negSucc 142114, Int.negSucc 867934, Int.ofNat 2357962, Int.negSucc 3941815, Int.negSucc 2424063, Int.ofNat 6699015, Int.ofNat 951305, Int.negSucc 6716196,
    Int.ofNat 740749, Int.ofNat 4943948, Int.negSucc 1708539, Int.negSucc 2678573, Int.ofNat 1737749, Int.ofNat 942848, Int.negSucc 1200371, Int.negSucc 70625,
    Int.ofNat 589800, Int.negSucc 176077, Int.negSucc 184128, Int.ofNat 145963, Int.ofNat 9789, Int.negSucc 60467, Int.ofNat 25806, Int.ofNat 7987,
    Int.negSucc 13157, Int.ofNat 5057, Int.ofNat 950, Int.negSucc 2047, Int.ofNat 1063, Int.negSucc 187, Int.negSucc 120, Int.ofNat 118,
    Int.negSucc 54, Int.ofNat 14, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 21209241075, Int.ofNat 37745679173, Int.negSucc 4873319394, Int.negSucc 81705868424, Int.ofNat 202677691670, Int.negSucc 292300920664, Int.ofNat 294474454105, Int.negSucc 213278861319,
    Int.ofNat 104287262984, Int.negSucc 23166412434, Int.negSucc 11744308111, Int.ofNat 15037288102, Int.negSucc 8219194820, Int.ofNat 2847526629, Int.negSucc 668013441, Int.ofNat 105911748,
    Int.negSucc 7954162, Int.negSucc 218983, Int.negSucc 1902759, Int.ofNat 129224, Int.ofNat 616742, Int.ofNat 1164812, Int.ofNat 534048, Int.negSucc 1873628,
    Int.ofNat 606501, Int.ofNat 1733461, Int.negSucc 2114500, Int.negSucc 464586, Int.ofNat 1212584, Int.negSucc 1325072, Int.ofNat 1307478, Int.ofNat 1204622,
    Int.negSucc 2026933, Int.ofNat 961556, Int.negSucc 407011, Int.negSucc 2494005, Int.ofNat 3894130, Int.ofNat 1720770, Int.negSucc 5676375, Int.ofNat 388436,
    Int.ofNat 4903954, Int.negSucc 1962976, Int.negSucc 2741439, Int.ofNat 2189029, Int.ofNat 822584, Int.negSucc 1507172, Int.ofNat 127149, Int.ofNat 692686,
    Int.negSucc 321252, Int.negSucc 175236, Int.ofNat 208710, Int.negSucc 21341, Int.negSucc 72074, Int.ofNat 43312, Int.ofNat 3696, Int.negSucc 17156,
    Int.ofNat 8644, Int.ofNat 249, Int.negSucc 2753, Int.ofNat 1697, Int.negSucc 383, Int.negSucc 164, Int.ofNat 199, Int.negSucc 99,
    Int.ofNat 26, Int.ofNat 0, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1574837646, Int.ofNat 4909245216, Int.negSucc 17195293802, Int.ofNat 48946953370, Int.negSucc 91541667437, Int.ofNat 119510600981, Int.negSucc 113102715276, Int.ofNat 76722890115,
    Int.negSucc 33324855373, Int.ofNat 3563749876, Int.ofNat 7505915169, Int.negSucc 6995799738, Int.ofNat 3511806033, Int.negSucc 1165233779, Int.ofNat 265633671, Int.negSucc 41324609,
    Int.ofNat 3245474, Int.negSucc 76436, Int.ofNat 885009, Int.ofNat 197328, Int.negSucc 35251, Int.negSucc 158165, Int.negSucc 327110, Int.ofNat 689898,
    Int.negSucc 591784, Int.negSucc 499951, Int.ofNat 19448, Int.ofNat 744517, Int.negSucc 110135, Int.negSucc 529831, Int.ofNat 1448435, Int.negSucc 1098234,
    Int.negSucc 809633, Int.ofNat 1449821, Int.negSucc 1530481, Int.ofNat 1058177, Int.ofNat 2208219, Int.negSucc 3957924, Int.negSucc 411473, Int.ofNat 4466436,
    Int.negSucc 1689442, Int.negSucc 2743533, Int.ofNat 2341483, Int.ofNat 743915, Int.negSucc 1697342, Int.ofNat 296322, Int.ofNat 752003, Int.negSucc 454532,
    Int.negSucc 145667, Int.ofNat 262577, Int.negSucc 61334, Int.negSucc 76068, Int.ofNat 61962, Int.negSucc 4607, Int.negSucc 19578, Int.ofNat 12975,
    Int.negSucc 1482, Int.negSucc 3091, Int.ofNat 2437, Int.negSucc 763, Int.negSucc 116, Int.ofNat 265, Int.negSucc 156, Int.ofNat 51,
    Int.negSucc 4, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3148937815, Int.negSucc 6791418746, Int.ofNat 10408508095, Int.negSucc 19744965977, Int.ofNat 31835928229, Int.negSucc 38730933544, Int.ofNat 34787475754, Int.negSucc 22139505224,
    Int.ofNat 8330480486, Int.ofNat 450948937, Int.negSucc 3196607002, Int.ofNat 2525194884, Int.negSucc 1194718489, Int.ofNat 383674975, Int.negSucc 85460932, Int.ofNat 13052341,
    Int.negSucc 613858, Int.negSucc 313504, Int.ofNat 454376, Int.negSucc 738697, Int.ofNat 642386, Int.negSucc 605484, Int.ofNat 286259, Int.negSucc 332107,
    Int.negSucc 190975, Int.ofNat 740322, Int.negSucc 616826, Int.ofNat 725791, Int.negSucc 532564, Int.ofNat 167597, Int.ofNat 406746, Int.negSucc 1501708,
    Int.ofNat 1426660, Int.negSucc 84527, Int.negSucc 983747, Int.ofNat 2016138, Int.negSucc 1899210, Int.negSucc 1239062, Int.ofNat 3607459, Int.negSucc 1007294,
    Int.negSucc 2658542, Int.ofNat 2180688, Int.ofNat 746524, Int.negSucc 1764404, Int.ofNat 392443, Int.ofNat 783512, Int.negSucc 555619, Int.negSucc 112113,
    Int.ofNat 304223, Int.negSucc 101221, Int.negSucc 74597, Int.ofNat 78872, Int.negSucc 14749, Int.negSucc 20326, Int.ofNat 17167, Int.negSucc 3791,
    Int.negSucc 3020, Int.ofNat 3113, Int.negSucc 1230, Int.ofNat 9, Int.ofNat 301, Int.negSucc 212, Int.ofNat 82, Int.negSucc 14,
    Int.negSucc 6, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1422394964, Int.ofNat 2950688167, Int.negSucc 3820417191, Int.ofNat 6096502420, Int.negSucc 8947160553, Int.ofNat 10299709485, Int.negSucc 8810708930, Int.ofNat 5222224906,
    Int.negSucc 1589853848, Int.negSucc 544260991, Int.ofNat 1063800508, Int.negSucc 750219140, Int.ofNat 337951939, Int.negSucc 104765085, Int.ofNat 22185843, Int.negSucc 2438389,
    Int.negSucc 759006, Int.ofNat 827258, Int.negSucc 682773, Int.ofNat 276081, Int.ofNat 1218, Int.negSucc 506160, Int.ofNat 787671, Int.negSucc 857863,
    Int.ofNat 945271, Int.negSucc 583241, Int.ofNat 134826, Int.ofNat 433441, Int.negSucc 1002448, Int.ofNat 1106472, Int.negSucc 922045, Int.ofNat 203211,
    Int.ofNat 1066791, Int.negSucc 1648421, Int.ofNat 1152133, Int.negSucc 75699, Int.negSucc 1697030, Int.ofNat 2438608, Int.negSucc 141010, Int.negSucc 2436860,
    Int.ofNat 1735106, Int.ofNat 823483, Int.negSucc 1697567, Int.ofNat 392342, Int.ofNat 793450, Int.negSucc 610983, Int.negSucc 85999, Int.ofNat 332921,
    Int.negSucc 135341, Int.negSucc 70376, Int.ofNat 93217, Int.negSucc 25212, Int.negSucc 19958, Int.ofNat 20997, Int.negSucc 6347, Int.negSucc 2675,
    Int.ofNat 3705, Int.negSucc 1732, Int.ofNat 184, Int.ofNat 314, Int.negSucc 265, Int.ofNat 116, Int.negSucc 26, Int.negSucc 4,
    Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 417686289, Int.negSucc 852493721, Int.ofNat 1027418599, Int.negSucc 1498011247, Int.ofNat 2068319087, Int.negSucc 2277137463, Int.ofNat 1854023164, Int.negSucc 1003897388,
    Int.ofNat 201992397, Int.ofNat 227589552, Int.negSucc 292545892, Int.ofNat 188624078, Int.negSucc 81011142, Int.ofNat 24061680, Int.negSucc 4766161, Int.ofNat 437452,
    Int.negSucc 132132, Int.ofNat 361663, Int.negSucc 746256, Int.ofNat 935106, Int.negSucc 1012571, Int.ofNat 940985, Int.negSucc 570303, Int.ofNat 147042,
    Int.ofNat 410362, Int.negSucc 861614, Int.ofNat 1072191, Int.negSucc 1009019, Int.ofNat 531208, Int.ofNat 224277, Int.negSucc 921549, Int.ofNat 1351601,
    Int.negSucc 1113369, Int.ofNat 17736, Int.ofNat 1045332, Int.negSucc 1562891, Int.ofNat 1178056, Int.ofNat 611934, Int.negSucc 2039907, Int.ofNat 1108070,
    Int.ofNat 928506, Int.negSucc 1502131, Int.ofNat 294836, Int.ofNat 783914, Int.negSucc 611066, Int.negSucc 76043, Int.ofNat 347436, Int.negSucc 158507,
    Int.negSucc 65604, Int.ofNat 104146, Int.negSucc 34773, Int.negSucc 18869, Int.ofNat 24325, Int.negSucc 8953, Int.negSucc 2139, Int.ofNat 4217,
    Int.negSucc 2250, Int.ofNat 393, Int.ofNat 310, Int.negSucc 315, Int.ofNat 153, Int.negSucc 41, Int.negSucc 1, Int.ofNat 8,
    Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 87960324, Int.ofNat 177988076, Int.negSucc 208180299, Int.ofNat 292731558, Int.negSucc 391833766, Int.ofNat 416849940, Int.negSucc 321036032, Int.ofNat 151444773,
    Int.negSucc 2305845, Int.negSucc 68433441, Int.ofNat 69143095, Int.negSucc 41671134, Int.ofNat 17584417, Int.negSucc 5723528, Int.ofNat 1830623, Int.negSucc 1093066,
    Int.ofNat 968423, Int.negSucc 904618, Int.ofNat 714992, Int.negSucc 372872, Int.negSucc 1399, Int.ofNat 465055, Int.negSucc 800952, Int.ofNat 1018832,
    Int.negSucc 966126, Int.ofNat 647512, Int.negSucc 113096, Int.negSucc 495930, Int.ofNat 979157, Int.negSucc 1132909, Int.ofNat 769128, Int.negSucc 82090,
    Int.negSucc 810226, Int.ofNat 1297995, Int.negSucc 938646, Int.ofNat 94272, Int.ofNat 1020585, Int.negSucc 1475226, Int.ofNat 446976, Int.ofNat 988498,
    Int.negSucc 1201523, Int.ofNat 127771, Int.ofNat 751775, Int.negSucc 555558, Int.negSucc 86015, Int.ofNat 347442, Int.negSucc 166710, Int.negSucc 62499,
    Int.ofNat 110926, Int.negSucc 42090, Int.negSucc 17514, Int.ofNat 26955, Int.negSucc 11372, Int.negSucc 1488, Int.ofNat 4632, Int.negSucc 2759,
    Int.ofNat 626, Int.ofNat 289, Int.negSucc 363, Int.ofNat 193, Int.negSucc 59, Int.ofNat 2, Int.ofNat 9, Int.negSucc 7,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 11760438, Int.negSucc 23764027, Int.ofNat 28467476, Int.negSucc 42193080, Int.ofNat 57743013, Int.negSucc 60355066, Int.ofNat 42858922, Int.negSucc 14571761,
    Int.negSucc 8556893, Int.ofNat 17488252, Int.negSucc 15088461, Int.ofNat 8804624, Int.negSucc 4002710, Int.ofNat 1600171, Int.negSucc 702500, Int.ofNat 304457,
    Int.ofNat 20902, Int.negSucc 302005, Int.ofNat 619445, Int.negSucc 796423, Int.ofNat 919268, Int.negSucc 816643, Int.ofNat 582804, Int.negSucc 176260,
    Int.negSucc 295834, Int.ofNat 699531, Int.negSucc 951606, Int.ofNat 857625, Int.negSucc 515598, Int.negSucc 111475, Int.ofNat 689354, Int.negSucc 990522,
    Int.ofNat 870564, Int.negSucc 161891, Int.negSucc 583480, Int.ofNat 1012202, Int.negSucc 827246, Int.negSucc 101196, Int.ofNat 942408, Int.negSucc 836362,
    Int.negSucc 61299, Int.ofNat 689415, Int.negSucc 453573, Int.negSucc 112352, Int.ofNat 332973, Int.negSucc 158517, Int.negSucc 62498, Int.ofNat 113213,
    Int.negSucc 46051, Int.negSucc 16424, Int.ofNat 28752, Int.negSucc 13333, Int.negSucc 837, Int.ofNat 4940, Int.negSucc 3222, Int.ofNat 864,
    Int.ofNat 255, Int.negSucc 405, Int.ofNat 233, Int.negSucc 78, Int.ofNat 7, Int.ofNat 9, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p6 : List (List Int) := [
  [
    Int.ofNat 73543, Int.negSucc 132422, Int.negSucc 686462, Int.ofNat 2819031, Int.negSucc 5299603, Int.ofNat 5764497, Int.negSucc 3409013, Int.negSucc 363897,
    Int.ofNat 3073342, Int.negSucc 3641914, Int.ofNat 2629042, Int.negSucc 1244080, Int.ofNat 253704, Int.ofNat 319453, Int.negSucc 558065, Int.ofNat 732634,
    Int.negSucc 744384, Int.ofNat 743859, Int.negSucc 574483, Int.ofNat 364828, Int.negSucc 46307, Int.negSucc 289763, Int.ofNat 570486, Int.negSucc 778909,
    Int.ofNat 748719, Int.negSucc 583066, Int.ofNat 172066, Int.ofNat 263375, Int.negSucc 648414, Int.ofNat 821069, Int.negSucc 608371, Int.ofNat 192318,
    Int.ofNat 406840, Int.negSucc 773028, Int.ofNat 684454, Int.negSucc 233169, Int.negSucc 433035, Int.ofNat 772700, Int.negSucc 462293, Int.negSucc 221091,
    Int.ofNat 591261, Int.negSucc 321916, Int.negSucc 145440, Int.ofNat 304160, Int.negSucc 135326, Int.negSucc 65607, Int.ofNat 110926, Int.negSucc 46051,
    Int.negSucc 16010, Int.ofNat 29659, Int.negSucc 14609, Int.negSucc 312, Int.ofNat 5144, Int.negSucc 3604, Int.ofNat 1085, Int.ofNat 212,
    Int.negSucc 440, Int.ofNat 271, Int.negSucc 98, Int.ofNat 13, Int.ofNat 9, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 303537, Int.ofNat 595158, Int.negSucc 418527, Int.ofNat 54743, Int.ofNat 401757, Int.negSucc 571884, Int.ofNat 424595, Int.negSucc 68393,
    Int.negSucc 82931, Int.ofNat 40184, Int.ofNat 226163, Int.negSucc 395729, Int.ofNat 532924, Int.negSucc 478563, Int.ofNat 411837, Int.negSucc 227575,
    Int.ofNat 48520, Int.ofNat 173378, Int.negSucc 386760, Int.ofNat 533921, Int.negSucc 648848, Int.ofNat 591147, Int.negSucc 484119, Int.ofNat 196477,
    Int.ofNat 94601, Int.negSucc 406002, Int.ofNat 609305, Int.negSucc 599318, Int.ofNat 439563, Int.negSucc 44833, Int.negSucc 316633, Int.ofNat 581240,
    Int.negSucc 577214, Int.ofNat 241686, Int.ofNat 178773, Int.negSucc 520410, Int.ofNat 513939, Int.negSucc 139159, Int.negSucc 312908, Int.ofNat 460317,
    Int.negSucc 182287, Int.negSucc 173063, Int.ofNat 261942, Int.negSucc 101063, Int.negSucc 70410, Int.ofNat 104153, Int.negSucc 42091, Int.negSucc 16424,
    Int.ofNat 29659, Int.negSucc 15051, Int.negSucc 20, Int.ofNat 5258, Int.negSucc 3875, Int.ofNat 1264, Int.ofNat 170, Int.negSucc 466,
    Int.ofNat 305, Int.negSucc 117, Int.ofNat 19, Int.ofNat 9, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 56939, Int.ofNat 157292, Int.negSucc 143246, Int.ofNat 232545, Int.negSucc 249163, Int.ofNat 304659, Int.negSucc 234049, Int.ofNat 204361,
    Int.negSucc 109276, Int.ofNat 85627, Int.negSucc 5679, Int.negSucc 52165, Int.ofNat 161099, Int.negSucc 268769, Int.ofNat 367653, Int.negSucc 467472,
    Int.ofNat 489011, Int.negSucc 513579, Int.ofNat 409002, Int.negSucc 312077, Int.ofNat 93596, Int.ofNat 95278, Int.negSucc 310435, Int.ofNat 455395,
    Int.negSucc 483478, Int.ofNat 426856, Int.negSucc 193407, Int.negSucc 44431, Int.ofNat 321891, Int.negSucc 456818, Int.ofNat 414592, Int.negSucc 219689,
    Int.negSucc 112855, Int.ofNat 349529, Int.negSucc 413780, Int.ofNat 236096, Int.ofNat 85909, Int.negSucc 322304, Int.ofNat 310720, Int.negSucc 56978,
    Int.negSucc 184631, Int.ofNat 208993, Int.negSucc 61440, Int.negSucc 74566, Int.ofNat 93209, Int.negSucc 34771, Int.negSucc 17514, Int.ofNat 28752,
    Int.negSucc 14609, Int.negSucc 20, Int.ofNat 5294, Int.negSucc 4016, Int.ofNat 1380, Int.ofNat 136, Int.negSucc 485, Int.ofNat 332,
    Int.negSucc 134, Int.ofNat 25, Int.ofNat 9, Int.negSucc 12, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 105551, Int.ofNat 223335, Int.negSucc 217911, Int.ofNat 232943, Int.negSucc 237077, Int.ofNat 260354, Int.negSucc 286824, Int.ofNat 316023,
    Int.negSucc 353492, Int.ofNat 366656, Int.negSucc 399955, Int.ofNat 382860, Int.negSucc 396699, Int.ofNat 331802, Int.negSucc 302322, Int.ofNat 180334,
    Int.negSucc 97237, Int.negSucc 58319, Int.ofNat 169934, Int.negSucc 292421, Int.ofNat 366249, Int.negSucc 368621, Int.ofNat 332169, Int.negSucc 179763,
    Int.ofNat 34757, Int.ofNat 172389, Int.negSucc 296210, Int.ofNat 353120, Int.negSucc 295988, Int.ofNat 114314, Int.ofNat 78888, Int.negSucc 269188,
    Int.ofNat 312195, Int.negSucc 213844, Int.ofNat 11979, Int.ofNat 193607, Int.negSucc 261590, Int.ofNat 164675, Int.ofNat 36212, Int.negSucc 174744,
    Int.ofNat 150177, Int.negSucc 22830, Int.negSucc 75629, Int.ofNat 78762, Int.negSucc 25188, Int.negSucc 18873, Int.ofNat 26956, Int.negSucc 13333,
    Int.negSucc 312, Int.ofNat 5258, Int.negSucc 4016, Int.ofNat 1421, Int.ofNat 117, Int.negSucc 496, Int.ofNat 352, Int.negSucc 147,
    Int.ofNat 31, Int.ofNat 8, Int.negSucc 12, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 143536, Int.negSucc 308553, Int.ofNat 281403, Int.negSucc 297782, Int.ofNat 262566, Int.negSucc 272999, Int.ofNat 226661, Int.negSucc 227173,
    Int.ofNat 164794, Int.negSucc 149113, Int.ofNat 69255, Int.negSucc 34189, Int.negSucc 56226, Int.ofNat 106637, Int.negSucc 188025, Int.ofNat 236710,
    Int.negSucc 276067, Int.ofNat 293545, Int.negSucc 257500, Int.ofNat 217645, Int.negSucc 101990, Int.ofNat 11941, Int.ofNat 127931, Int.negSucc 207058,
    Int.ofNat 266252, Int.negSucc 251703, Int.ofNat 162160, Int.negSucc 46030, Int.negSucc 112861, Int.ofNat 202194, Int.negSucc 237560, Int.ofNat 164778,
    Int.negSucc 24697, Int.negSucc 113856, Int.ofNat 197529, Int.negSucc 162270, Int.ofNat 45016, Int.ofNat 88244, Int.negSucc 144793, Int.ofNat 92059,
    Int.ofNat 9061, Int.negSucc 71887, Int.ofNat 61922, Int.negSucc 14741, Int.negSucc 19959, Int.ofNat 24326, Int.negSucc 11372, Int.negSucc 837,
    Int.ofNat 5144, Int.negSucc 3875, Int.ofNat 1380, Int.ofNat 117, Int.negSucc 499, Int.ofNat 362, Int.negSucc 156, Int.ofNat 35,
    Int.ofNat 7, Int.negSucc 13, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 15482, Int.negSucc 51484, Int.ofNat 39606, Int.negSucc 67491, Int.ofNat 64865, Int.negSucc 97785, Int.ofNat 104201, Int.negSucc 137976,
    Int.ofNat 151515, Int.negSucc 178814, Int.ofNat 194320, Int.negSucc 204188, Int.ofNat 212734, Int.negSucc 192728, Int.ofNat 183525, Int.negSucc 126025,
    Int.ofNat 92819, Int.negSucc 5692, Int.negSucc 43248, Int.ofNat 127827, Int.negSucc 164143, Int.ofNat 196407, Int.negSucc 184343, Int.ofNat 131125,
    Int.negSucc 63905, Int.negSucc 43806, Int.ofNat 112215, Int.negSucc 175569, Int.ofNat 163223, Int.negSucc 108729, Int.ofNat 13877, Int.ofNat 88056,
    Int.negSucc 140030, Int.ofNat 136524, Int.negSucc 61602, Int.negSucc 32808, Int.ofNat 100475, Int.negSucc 102022, Int.ofNat 41483, Int.ofNat 30403,
    Int.negSucc 62949, Int.ofNat 44213, Int.negSucc 4877, Int.negSucc 20257, Int.ofNat 20982, Int.negSucc 8950, Int.negSucc 1489, Int.ofNat 4940,
    Int.negSucc 3604, Int.ofNat 1264, Int.ofNat 136, Int.negSucc 496, Int.ofNat 362, Int.negSucc 159, Int.ofNat 37, Int.ofNat 7,
    Int.negSucc 13, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 74780, Int.ofNat 154690, Int.negSucc 148038, Int.ofNat 152566, Int.negSucc 142126, Int.ofNat 145576, Int.negSucc 128064, Int.ofNat 128695,
    Int.negSucc 100523, Int.ofNat 95817, Int.negSucc 54715, Int.ofNat 42787, Int.ofNat 9432, Int.negSucc 27451, Int.ofNat 81765, Int.negSucc 99192,
    Int.ofNat 138204, Int.negSucc 142640, Int.ofNat 145553, Int.negSucc 124902, Int.ofNat 81519, Int.negSucc 37067, Int.negSucc 34485, Int.ofNat 76874,
    Int.negSucc 127578, Int.ofNat 127766, Int.negSucc 111518, Int.ofNat 56725, Int.ofNat 12572, Int.negSucc 71145, Int.ofNat 111098, Int.negSucc 99444,
    Int.ofNat 56466, Int.ofNat 11576, Int.negSucc 66079, Int.ofNat 83028, Int.negSucc 56747, Int.ofNat 3724, Int.ofNat 39942, Int.negSucc 49860,
    Int.ofNat 27363, Int.ofNat 3181, Int.negSucc 19433, Int.ofNat 17132, Int.negSucc 6339, Int.negSucc 2140, Int.ofNat 4632, Int.negSucc 3222,
    Int.ofNat 1085, Int.ofNat 170, Int.negSucc 485, Int.ofNat 352, Int.negSucc 156, Int.ofNat 37, Int.ofNat 7, Int.negSucc 14,
    Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3562, Int.ofNat 3537, Int.ofNat 3361, Int.ofNat 10853, Int.negSucc 7911, Int.ofNat 25226, Int.negSucc 26282, Int.ofNat 45468,
    Int.negSucc 49957, Int.ofNat 68292, Int.negSucc 74356, Int.ofNat 87076, Int.negSucc 91051, Int.ofNat 91743, Int.negSucc 88672, Int.ofNat 71682,
    Int.negSucc 57825, Int.ofNat 23111, Int.negSucc 443, Int.negSucc 41046, Int.ofNat 61192, Int.negSucc 87412, Int.ofNat 87769, Int.negSucc 77756,
    Int.ofNat 50026, Int.negSucc 6464, Int.negSucc 31119, Int.ofNat 70770, Int.negSucc 79252, Int.ofNat 72351, Int.negSucc 35844, Int.negSucc 8421,
    Int.ofNat 46534, Int.negSucc 64743, Int.ofNat 51013, Int.negSucc 18878, Int.negSucc 18839, Int.ofNat 38938, Int.negSucc 34738, Int.ofNat 12966,
    Int.ofNat 8651, Int.negSucc 17422, Int.ofNat 13059, Int.negSucc 3814, Int.negSucc 2670, Int.ofNat 4216, Int.negSucc 2758, Int.ofNat 864,
    Int.ofNat 212, Int.negSucc 466, Int.ofNat 332, Int.negSucc 147, Int.ofNat 35, Int.ofNat 7, Int.negSucc 14, Int.ofNat 9,
    Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p7 : List (List Int) := [
  [
    Int.ofNat 35916, Int.negSucc 73191, Int.ofNat 71397, Int.negSucc 72820, Int.ofNat 69483, Int.negSucc 70832, Int.ofNat 64317, Int.negSucc 64839,
    Int.ofNat 53253, Int.negSucc 51755, Int.ofNat 33612, Int.negSucc 29001, Int.ofNat 4431, Int.ofNat 3254, Int.negSucc 30920, Int.ofNat 39235,
    Int.negSucc 62469, Int.ofNat 66067, Int.negSucc 74580, Int.ofNat 67246, Int.negSucc 53591, Int.ofNat 33763, Int.negSucc 1860, Int.negSucc 21245,
    Int.ofNat 51894, Int.negSucc 59763, Int.ofNat 64653, Int.negSucc 45372, Int.ofNat 19962, Int.ofNat 11788, Int.negSucc 38475, Int.ofNat 48013,
    Int.negSucc 42749, Int.ofNat 19178, Int.ofNat 6620, Int.negSucc 27010, Int.ofNat 30914, Int.negSucc 20033, Int.ofNat 2184, Int.ofNat 11307,
    Int.negSucc 14437, Int.ofNat 9093, Int.negSucc 1613, Int.negSucc 2987, Int.ofNat 3698, Int.negSucc 2248, Int.ofNat 625, Int.ofNat 255,
    Int.negSucc 440, Int.ofNat 305, Int.negSucc 134, Int.ofNat 31, Int.ofNat 7, Int.negSucc 13, Int.ofNat 9, Int.negSucc 4,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5977, Int.ofNat 9693, Int.negSucc 10358, Int.ofNat 6614, Int.negSucc 5484, Int.ofNat 344, Int.ofNat 2777, Int.negSucc 9054,
    Int.ofNat 14118, Int.negSucc 20785, Int.ofNat 27107, Int.negSucc 32588, Int.ofNat 38470, Int.negSucc 40265, Int.ofNat 42989, Int.negSucc 38303,
    Int.ofNat 35052, Int.negSucc 22566, Int.ofNat 12573, Int.ofNat 4979, Int.negSucc 17930, Int.ofNat 32406, Int.negSucc 39863, Int.ofNat 40935,
    Int.negSucc 35153, Int.ofNat 19336, Int.negSucc 2657, Int.negSucc 18524, Int.ofNat 30575, Int.negSucc 36755, Int.ofNat 29711, Int.negSucc 14655,
    Int.negSucc 3653, Int.ofNat 19376, Int.negSucc 24498, Int.ofNat 20225, Int.negSucc 7809, Int.negSucc 4449, Int.ofNat 11472, Int.negSucc 10890,
    Int.ofNat 5551, Int.ofNat 93, Int.negSucc 3048, Int.ofNat 3103, Int.negSucc 1730, Int.ofNat 392, Int.ofNat 289, Int.negSucc 405,
    Int.ofNat 271, Int.negSucc 117, Int.ofNat 25, Int.ofNat 8, Int.negSucc 13, Int.ofNat 9, Int.negSucc 4, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14475, Int.ofNat 29801, Int.negSucc 29018, Int.ofNat 29988, Int.negSucc 28986, Int.ofNat 29877, Int.negSucc 28145, Int.ofNat 28497,
    Int.negSucc 25351, Int.ofNat 24482, Int.negSucc 19236, Int.ofNat 16442, Int.negSucc 8779, Int.ofNat 3774, Int.ofNat 5647, Int.negSucc 12080,
    Int.ofNat 21046, Int.negSucc 26555, Int.ofNat 31346, Int.negSucc 32429, Int.ofNat 29369, Int.negSucc 23474, Int.ofNat 12131, Int.negSucc 925,
    Int.negSucc 13023, Int.ofNat 22230, Int.negSucc 28687, Int.ofNat 27467, Int.negSucc 20466, Int.ofNat 8804, Int.ofNat 4709, Int.negSucc 14801,
    Int.ofNat 19784, Int.negSucc 17060, Int.ofNat 9327, Int.ofNat 356, Int.negSucc 7528, Int.ofNat 9769, Int.negSucc 7317, Int.ofNat 2674,
    Int.ofNat 1230, Int.negSucc 2862, Int.ofNat 2472, Int.negSucc 1239, Int.ofNat 186, Int.ofNat 309, Int.negSucc 363, Int.ofNat 233,
    Int.negSucc 98, Int.ofNat 19, Int.ofNat 9, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3680, Int.negSucc 7578, Int.ofNat 6620, Int.negSucc 6168, Int.ofNat 4337, Int.negSucc 3234, Int.ofNat 392, Int.ofNat 1328,
    Int.negSucc 5203, Int.ofNat 7372, Int.negSucc 11991, Int.ofNat 14125, Int.negSucc 18677, Int.ofNat 19860, Int.negSucc 22929, Int.ofNat 21914,
    Int.negSucc 21805, Int.ofNat 17576, Int.negSucc 13249, Int.ofNat 6088, Int.ofNat 1478, Int.negSucc 8998, Int.ofNat 16100, Int.negSucc 19541,
    Int.ofNat 21295, Int.negSucc 17356, Int.ofNat 11875, Int.negSucc 2588, Int.negSucc 5559, Int.ofNat 12437, Int.negSucc 15154, Int.ofNat 13279,
    Int.negSucc 8169, Int.ofNat 943, Int.ofNat 4693, Int.negSucc 7830, Int.ofNat 7129, Int.negSucc 4177, Int.ofNat 592, Int.ofNat 1812,
    Int.negSucc 2480, Int.ofNat 1849, Int.negSucc 807, Int.ofNat 20, Int.ofNat 312, Int.negSucc 315, Int.ofNat 193, Int.negSucc 78,
    Int.ofNat 13, Int.ofNat 9, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6377, Int.negSucc 12603, Int.ofNat 13060, Int.negSucc 13128, Int.ofNat 13883, Int.negSucc 13988, Int.ofNat 14915, Int.negSucc 14765,
    Int.ofNat 15593, Int.negSucc 14787, Int.ofNat 15087, Int.negSucc 13176, Int.ofNat 12445, Int.negSucc 9111, Int.ofNat 6991, Int.negSucc 2369,
    Int.negSucc 965, Int.ofNat 5930, Int.negSucc 9419, Int.ofNat 12893, Int.negSucc 14688, Int.ofNat 14623, Int.negSucc 13076, Int.ofNat 8771,
    Int.negSucc 4139, Int.negSucc 2232, Int.ofNat 6878, Int.negSucc 10814, Int.ofNat 11485, Int.negSucc 9869, Int.ofNat 5906, Int.negSucc 888,
    Int.negSucc 3345, Int.ofNat 6086, Int.negSucc 6136, Int.ofNat 4466, Int.negSucc 1683, Int.negSucc 661, Int.ofNat 1942, Int.negSucc 1978,
    Int.ofNat 1280, Int.negSucc 455, Int.negSucc 97, Int.ofNat 296, Int.negSucc 264, Int.ofNat 153, Int.negSucc 59, Int.ofNat 7,
    Int.ofNat 9, Int.negSucc 11, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3349, Int.ofNat 6728, Int.negSucc 6502, Int.ofNat 6293, Int.negSucc 5863, Int.ofNat 5327, Int.negSucc 4648, Int.ofNat 3673,
    Int.negSucc 2693, Int.ofNat 1198, Int.ofNat 83, Int.negSucc 2055, Int.ofNat 3500, Int.negSucc 5666, Int.ofNat 6912, Int.negSucc 8678,
    Int.ofNat 9140, Int.negSucc 9690, Int.ofNat 8757, Int.negSucc 7441, Int.ofNat 4945, Int.negSucc 1908, Int.negSucc 1347, Int.ofNat 4708,
    Int.negSucc 6937, Int.ofNat 8461, Int.negSucc 7970, Int.ofNat 6423, Int.negSucc 3397, Int.ofNat 125, Int.ofNat 2836, Int.negSucc 4711,
    Int.ofNat 4972, Int.negSucc 3970, Int.ofNat 2007, Int.negSucc 93, Int.negSucc 1286, Int.ofNat 1733, Int.negSucc 1449, Int.ofNat 799,
    Int.negSucc 191, Int.negSucc 166, Int.ofNat 266, Int.negSucc 212, Int.ofNat 117, Int.negSucc 41, Int.ofNat 2, Int.ofNat 9,
    Int.negSucc 9, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2158, Int.ofNat 4194, Int.negSucc 4553, Int.ofNat 4651, Int.negSucc 5234, Int.ofNat 5502, Int.negSucc 6248, Int.ofNat 6589,
    Int.negSucc 7369, Int.ofNat 7620, Int.negSucc 8213, Int.ofNat 8143, Int.negSucc 8245, Int.ofNat 7592, Int.negSucc 6901, Int.ofNat 5492,
    Int.negSucc 3879, Int.ofNat 1813, Int.ofNat 449, Int.negSucc 2632, Int.ofNat 4754, Int.negSucc 6129, Int.ofNat 7041, Int.negSucc 6760,
    Int.ofNat 5803, Int.negSucc 3853, Int.ofNat 1550, Int.ofNat 840, Int.negSucc 2820, Int.ofNat 3913, Int.negSucc 4093, Int.ofNat 3265,
    Int.negSucc 1913, Int.ofNat 396, Int.ofNat 778, Int.negSucc 1370, Int.ofNat 1364, Int.negSucc 953, Int.ofNat 428, Int.negSucc 13,
    Int.negSucc 194, Int.ofNat 226, Int.negSucc 164, Int.ofNat 84, Int.negSucc 27, Int.negSucc 1, Int.ofNat 9, Int.negSucc 8,
    Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2986, Int.negSucc 5915, Int.ofNat 6034, Int.negSucc 6006, Int.ofNat 6175, Int.negSucc 6102, Int.ofNat 6265, Int.negSucc 6034,
    Int.ofNat 6085, Int.negSucc 5556, Int.ofNat 5359, Int.negSucc 4407, Int.ofNat 3835, Int.negSucc 2428, Int.ofNat 1452, Int.ofNat 250,
    Int.negSucc 1458, Int.ofNat 3032, Int.negSucc 4055, Int.ofNat 4888, Int.negSucc 5186, Int.ofNat 4786, Int.negSucc 4050, Int.ofNat 2493,
    Int.negSucc 1039, Int.negSucc 804, Int.ofNat 2032, Int.negSucc 2958, Int.ofNat 3080, Int.negSucc 2583, Int.ofNat 1681, Int.negSucc 520,
    Int.negSucc 381, Int.ofNat 1007, Int.negSucc 1127, Int.ofNat 933, Int.negSucc 543, Int.ofNat 167, Int.ofNat 88, Int.negSucc 191,
    Int.ofNat 181, Int.negSucc 120, Int.ofNat 57, Int.negSucc 15, Int.negSucc 3, Int.ofNat 8, Int.negSucc 7, Int.ofNat 4,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p8 : List (List Int) := [
  [
    Int.negSucc 995, Int.ofNat 2010, Int.negSucc 1939, Int.ofNat 1892, Int.negSucc 1768, Int.ofNat 1631, Int.negSucc 1440, Int.ofNat 1181,
    Int.negSucc 911, Int.ofNat 506, Int.negSucc 158, Int.negSucc 381, Int.ofNat 772, Int.negSucc 1373, Int.ofNat 1713, Int.negSucc 2219,
    Int.ofNat 2360, Int.negSucc 2558, Int.ofNat 2353, Int.negSucc 2074, Int.ofNat 1487, Int.negSucc 762, Int.negSucc 14, Int.ofNat 855,
    Int.negSucc 1414, Int.ofNat 1864, Int.negSucc 1836, Int.ofNat 1605, Int.negSucc 1028, Int.ofNat 376, Int.ofNat 237, Int.negSucc 691,
    Int.ofNat 843, Int.negSucc 785, Int.ofNat 528, Int.negSucc 245, Int.ofNat 1, Int.ofNat 131, Int.negSucc 167, Int.ofNat 136,
    Int.negSucc 83, Int.ofNat 36, Int.negSucc 7, Int.negSucc 5, Int.ofNat 7, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 509, Int.ofNat 984, Int.negSucc 1079, Int.ofNat 1099, Int.negSucc 1253, Int.ofNat 1314, Int.negSucc 1513, Int.ofNat 1592,
    Int.negSucc 1804, Int.ofNat 1861, Int.negSucc 2034, Int.ofNat 2013, Int.negSucc 2074, Int.ofNat 1916, Int.negSucc 1789, Int.ofNat 1456,
    Int.negSucc 1107, Int.ofNat 624, Int.negSucc 109, Int.negSucc 403, Int.ofNat 912, Int.negSucc 1252, Int.ofNat 1522, Int.negSucc 1511,
    Int.ofNat 1389, Int.negSucc 1023, Int.ofNat 595, Int.negSucc 112, Int.negSucc 307, Int.ofNat 580, Int.negSucc 706, Int.ofNat 640,
    Int.negSucc 480, Int.ofNat 255, Int.negSucc 58, Int.negSucc 77, Int.ofNat 135, Int.negSucc 132, Int.ofNat 96, Int.negSucc 53,
    Int.ofNat 20, Int.negSucc 1, Int.negSucc 5, Int.ofNat 6, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 735, Int.negSucc 1453, Int.ofNat 1499, Int.negSucc 1500, Int.ofNat 1572, Int.negSucc 1572, Int.ofNat 1657, Int.negSucc 1626,
    Int.ofNat 1697, Int.negSucc 1596, Int.ofNat 1613, Int.negSucc 1405, Int.ofNat 1326, Int.negSucc 992, Int.ofNat 791, Int.negSucc 357,
    Int.ofNat 58, Int.ofNat 381, Int.negSucc 691, Int.ofNat 988, Int.negSucc 1173, Int.ofNat 1189, Int.negSucc 1141, Int.ofNat 856,
    Int.negSucc 598, Int.ofNat 178, Int.ofNat 115, Int.negSucc 403, Int.ofNat 527, Int.negSucc 531, Int.ofNat 445, Int.negSucc 267,
    Int.ofNat 118, Int.ofNat 24, Int.negSucc 89, Int.ofNat 113, Int.negSucc 94, Int.ofNat 63, Int.negSucc 31, Int.ofNat 9,
    Int.ofNat 1, Int.negSucc 5, Int.ofNat 5, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 380, Int.ofNat 758, Int.negSucc 762, Int.ofNat 758, Int.negSucc 765, Int.ofNat 749, Int.negSucc 753, Int.ofNat 709,
    Int.negSucc 699, Int.ofNat 612, Int.negSucc 575, Int.ofNat 433, Int.negSucc 361, Int.ofNat 167, Int.negSucc 62, Int.negSucc 153,
    Int.ofNat 265, Int.negSucc 445, Int.ofNat 520, Int.negSucc 591, Int.ofNat 580, Int.negSucc 499, Int.ofNat 393, Int.negSucc 196,
    Int.ofNat 49, Int.ofNat 148, Int.negSucc 238, Int.ofNat 313, Int.negSucc 290, Int.ofNat 224, Int.negSucc 133, Int.ofNat 28,
    Int.ofNat 33, Int.negSucc 77, Int.ofNat 75, Int.negSucc 62, Int.ofNat 36, Int.negSucc 16, Int.ofNat 2, Int.ofNat 3,
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 62, Int.negSucc 128, Int.ofNat 118, Int.negSucc 115, Int.ofNat 100, Int.negSucc 88, Int.ofNat 66, Int.negSucc 44,
    Int.ofNat 16, Int.ofNat 16, Int.negSucc 48, Int.ofNat 89, Int.negSucc 120, Int.ofNat 163, Int.negSucc 183, Int.ofNat 214,
    Int.negSucc 211, Int.ofNat 215, Int.negSucc 183, Int.ofNat 150, Int.negSucc 91, Int.ofNat 30, Int.ofNat 32, Int.negSucc 94,
    Int.ofNat 129, Int.negSucc 155, Int.ofNat 142, Int.negSucc 119, Int.ofNat 71, Int.negSucc 25, Int.negSucc 16, Int.ofNat 45,
    Int.negSucc 52, Int.ofNat 49, Int.negSucc 34, Int.ofNat 19, Int.negSucc 6, Int.negSucc 0, Int.ofNat 4, Int.negSucc 4,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 62, Int.negSucc 121, Int.ofNat 130, Int.negSucc 132, Int.ofNat 147, Int.negSucc 151, Int.ofNat 171, Int.negSucc 175,
    Int.ofNat 196, Int.negSucc 196, Int.ofNat 212, Int.negSucc 203, Int.ofNat 208, Int.negSucc 184, Int.ofNat 171, Int.negSucc 131,
    Int.ofNat 97, Int.negSucc 46, Int.negSucc 0, Int.ofNat 47, Int.negSucc 91, Int.ofNat 118, Int.negSucc 139, Int.ofNat 131,
    Int.negSucc 120, Int.ofNat 84, Int.negSucc 50, Int.ofNat 11, Int.ofNat 19, Int.negSucc 38, Int.ofNat 47, Int.negSucc 41,
    Int.ofNat 33, Int.negSucc 19, Int.ofNat 9, Int.negSucc 1, Int.negSucc 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 68, Int.ofNat 136, Int.negSucc 141, Int.ofNat 141, Int.negSucc 150, Int.ofNat 151, Int.negSucc 162, Int.ofNat 160,
    Int.negSucc 170, Int.ofNat 162, Int.negSucc 168, Int.ofNat 149, Int.negSucc 146, Int.ofNat 114, Int.negSucc 99, Int.ofNat 56,
    Int.negSucc 30, Int.negSucc 14, Int.ofNat 44, Int.negSucc 77, Int.ofNat 99, Int.negSucc 105, Int.ofNat 108, Int.negSucc 86,
    Int.ofNat 68, Int.negSucc 32, Int.ofNat 8, Int.ofNat 18, Int.negSucc 31, Int.ofNat 36, Int.negSucc 33, Int.ofNat 23,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 41, Int.negSucc 83, Int.ofNat 85, Int.negSucc 85, Int.ofNat 89, Int.negSucc 89, Int.ofNat 93, Int.negSucc 91,
    Int.ofNat 95, Int.negSucc 89, Int.ofNat 90, Int.negSucc 77, Int.ofNat 74, Int.negSucc 54, Int.ofNat 44, Int.negSucc 19,
    Int.ofNat 4, Int.ofNat 19, Int.negSucc 34, Int.ofNat 50, Int.negSucc 59, Int.ofNat 59, Int.negSucc 57, Int.ofNat 42,
    Int.negSucc 30, Int.ofNat 9, Int.ofNat 2, Int.negSucc 16, Int.ofNat 20, Int.negSucc 20, Int.ofNat 17, Int.negSucc 9,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p9 : List (List Int) := [
  [
    Int.negSucc 19, Int.ofNat 38, Int.negSucc 39, Int.ofNat 39, Int.negSucc 40, Int.ofNat 40, Int.negSucc 42, Int.ofNat 40,
    Int.negSucc 42, Int.ofNat 38, Int.negSucc 39, Int.ofNat 32, Int.negSucc 30, Int.ofNat 21, Int.negSucc 16, Int.ofNat 5,
    Int.ofNat 0, Int.negSucc 11, Int.ofNat 17, Int.negSucc 24, Int.ofNat 27, Int.negSucc 26, Int.ofNat 24, Int.negSucc 16,
    Int.ofNat 11, Int.negSucc 1, Int.negSucc 2, Int.ofNat 8, Int.negSucc 9, Int.ofNat 8, Int.negSucc 6, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7, Int.negSucc 14, Int.ofNat 15, Int.negSucc 15, Int.ofNat 15, Int.negSucc 15, Int.ofNat 15, Int.negSucc 15,
    Int.ofNat 15, Int.negSucc 14, Int.ofNat 14, Int.negSucc 11, Int.ofNat 10, Int.negSucc 7, Int.ofNat 5, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 5, Int.negSucc 7, Int.ofNat 9, Int.negSucc 10, Int.ofNat 9, Int.negSucc 8, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 4, Int.negSucc 5, Int.ofNat 5, Int.negSucc 5, Int.ofNat 4,
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_M : List (List Int) := st_LL_bxc3_p0 ++ st_LL_bxc3_p1 ++ st_LL_bxc3_p2 ++ st_LL_bxc3_p3 ++ st_LL_bxc3_p4 ++ st_LL_bxc3_p5 ++ st_LL_bxc3_p6 ++ st_LL_bxc3_p7 ++ st_LL_bxc3_p8 ++ st_LL_bxc3_p9
private def st_LL_bxc3 : List (List Int) × Nat := (st_LL_bxc3_M, 376692136945)
private theorem cert_LL_bxc3_s0 :
    bsCheckConv80Slice (bsPrepBCx true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 0 (st_LL_bxc3).1 1759 = true := by decide +kernel
private theorem cert_LL_bxc3_s1 :
    bsCheckConv80Slice (bsPrepBCx true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 16 (st_LL_bxc3).1 707 = true := by decide +kernel
private theorem cert_LL_bxc3_s2 :
    bsCheckConv80Slice (bsPrepBCx true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 32 (st_LL_bxc3).1 709 = true := by decide +kernel
private theorem cert_LL_bxc3_s3 :
    bsCheckConv80Slice (bsPrepBCx true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 48 (st_LL_bxc3).1 731 = true := by decide +kernel
private theorem cert_LL_bxc3_s4 :
    bsCheckConv80Slice (bsPrepBCx true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 64 (st_LL_bxc3).1 710 = true := by decide +kernel
private theorem cert_LL_bxc3_sj :
    bsCheckConv80Join (bsPrepBCx true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) st_LL_bxc3 1759 707 709 731 710 = true := by decide +kernel

private theorem cert_LL_bxc3 :
    bTube2DEq (fStageBCxChunk true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc3 = true :=
  cert_fStageBCxChunk_split5 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs st_LL_bxc3
    1759 707 709 731 710 cert_LL_bxc3_s0 cert_LL_bxc3_s1 cert_LL_bxc3_s2 cert_LL_bxc3_s3 cert_LL_bxc3_s4 cert_LL_bxc3_sj
private def st_LL_bx0_p0 : List (List Int) := [
  [
    Int.negSucc 69956260023125673185280, Int.ofNat 132713669575094580270079, Int.negSucc 106927595403302864145018, Int.ofNat 59299305619595839281427, Int.negSucc 1704820380848040539601, Int.negSucc 41624413017558038684781, Int.ofNat 53427055018590194124325, Int.negSucc 37447084720461975946981,
    Int.ofNat 12503086252089260780256, Int.ofNat 4643178605529818125728, Int.negSucc 9520461664261124671990, Int.ofNat 7039680704240728975084, Int.negSucc 3295945056767802101421, Int.ofNat 1041698052538694059904, Int.negSucc 217551363702156781621, Int.ofNat 28652549673862329910,
    Int.negSucc 1893956347868515916, Int.negSucc 457216068828490689, Int.ofNat 70548395589302168, Int.ofNat 86534869435492019, Int.ofNat 20783719270253270, Int.negSucc 10654062492208511, Int.negSucc 11486146016271048, Int.negSucc 3398586170816129,
    Int.ofNat 1853388142885450, Int.ofNat 2449383462302159, Int.ofNat 864531148443715, Int.negSucc 459354687967778, Int.negSucc 694188622005947, Int.negSucc 261667719826289, Int.ofNat 148075441738473, Int.ofNat 231632879314057,
    Int.ofNat 88987321734071, Int.negSucc 58457472785508, Int.negSucc 87702205856919, Int.negSucc 29622087886131, Int.ofNat 26451881396894, Int.ofNat 36050080936519, Int.ofNat 10707751522279, Int.negSucc 15440796672790,
    Int.negSucc 18033853507754, Int.negSucc 876074381511, Int.ofNat 12291004569467, Int.ofNat 7327997812994, Int.negSucc 5492273370790, Int.negSucc 7859540747564, Int.ofNat 1451709759500, Int.ofNat 6413425356239,
    Int.ofNat 145498960394, Int.negSucc 4988818500273, Int.negSucc 225218363187, Int.ofNat 3923292222817, Int.negSucc 468278939487, Int.negSucc 2860053191360, Int.ofNat 1295279043154, Int.ofNat 1460642479702,
    Int.negSucc 1617501137443, Int.ofNat 146081538728, Int.ofNat 879194041216, Int.negSucc 841672448732, Int.ofNat 176008000161, Int.ofNat 262999526854, Int.negSucc 291971169164, Int.ofNat 177279466209,
    Int.negSucc 36181388270, Int.negSucc 28471817064, Int.ofNat 36322310208, Int.negSucc 28562293027, Int.ofNat 14123894274, Int.negSucc 6904214015, Int.ofNat 2424042559, Int.negSucc 897826054,
    Int.ofNat 246547552, Int.negSucc 73186794, Int.ofNat 16318586, Int.negSucc 3963564, Int.ofNat 731032, Int.negSucc 145137, Int.ofNat 22362, Int.negSucc 3489
],
  [
    Int.ofNat 129342192089056596633261, Int.negSucc 245432611637729632238383, Int.ofNat 197713475824988418465196, Int.negSucc 109190595254134081193154, Int.ofNat 1941784194109662551681, Int.ofNat 78678310643971816588813, Int.negSucc 100330724236785136888279, Int.ofNat 70065350773142385708409,
    Int.negSucc 23181296448415554915965, Int.negSucc 8935715160266675341283, Int.ofNat 17988080978710333915812, Int.negSucc 13256931065735619317675, Int.ofNat 6196139962454544684875, Int.negSucc 1956182164250309079737, Int.ofNat 408556747418127607241, Int.negSucc 54041300055458400461,
    Int.ofNat 3650832525586163768, Int.ofNat 846992634942863965, Int.negSucc 128433045757710957, Int.negSucc 163989956524518665, Int.negSucc 39875792147862469, Int.ofNat 20037987118194028, Int.ofNat 21747949089914438, Int.ofNat 6464379329582870,
    Int.negSucc 3474184574585734, Int.negSucc 4629251296069647, Int.negSucc 1640813663628387, Int.ofNat 859733922963867, Int.ofNat 1307389664535883, Int.ofNat 502985607630538, Int.negSucc 278372072062788, Int.negSucc 440288181867625,
    Int.negSucc 167201475075032, Int.ofNat 106193773302061, Int.ofNat 166007882943803, Int.ofNat 62833261015616, Int.negSucc 51443289653641, Int.negSucc 73610635769817, Int.negSucc 19024643546387, Int.ofNat 32055534957660,
    Int.ofNat 33556137880832, Int.ofNat 730256249381, Int.negSucc 22922247098568, Int.negSucc 13871484219895, Int.ofNat 9938004407767, Int.ofNat 15108174146005, Int.negSucc 2164870532517, Int.negSucc 12239194955966,
    Int.negSucc 902658593545, Int.ofNat 9360444277367, Int.ofNat 959623679780, Int.negSucc 7200310995313, Int.ofNat 585081697061, Int.ofNat 5090867493144, Int.negSucc 2424143755681, Int.negSucc 2502456539634,
    Int.ofNat 3245621770814, Int.negSucc 311125790495, Int.negSucc 1837956308696, Int.ofNat 1481571640883, Int.negSucc 336221091024, Int.negSucc 454426769088, Int.ofNat 605334948720, Int.negSucc 309454988610,
    Int.ofNat 72492556270, Int.ofNat 49383199903, Int.negSucc 75864376039, Int.ofNat 49528521448, Int.negSucc 29374259749, Int.ofNat 11933503001, Int.negSucc 5040209582, Int.ofNat 1546582478,
    Int.negSucc 512474964, Int.ofNat 125753869, Int.negSucc 33831964, Int.ofNat 6812440, Int.negSucc 1502077, Int.ofNat 251536, Int.negSucc 44694, Int.ofNat 6265
],
  [
    Int.negSucc 87512127547692411946926, Int.ofNat 163739468714312192447969, Int.negSucc 125844931644366812699368, Int.ofNat 60363225518051628036340, Int.ofNat 14417975054928767993466, Int.negSucc 66511987913917866549302, Int.ofNat 75546038706757918700756, Int.negSucc 49336061249440299993231,
    Int.ofNat 14125564257642166422268, Int.ofNat 8453986768977515091352, Int.negSucc 13890946388601511943588, Int.ofNat 9750144243925457751606, Int.negSucc 4405656077670357682912, Int.ofNat 1341426275646685251944, Int.negSucc 266474446543572679786, Int.ofNat 32645553192383085745,
    Int.negSucc 1796996213594077745, Int.negSucc 704506511128117313, Int.ofNat 81227953196191959, Int.ofNat 128491322019165624, Int.ofNat 32873575720576098, Int.negSucc 14934044758271269, Int.negSucc 16707519485211182, Int.negSucc 5067450695550975,
    Int.ofNat 2528302161343622, Int.ofNat 3469887400803936, Int.ofNat 1282000058525253, Int.negSucc 599415988896450, Int.negSucc 975566654722402, Int.negSucc 392961994753452, Int.ofNat 188217223792641, Int.ofNat 325645532891681,
    Int.ofNat 136801337444568, Int.negSucc 75027022892508, Int.negSucc 124159136450806, Int.negSucc 45876965455714, Int.ofNat 33750487149129, Int.ofNat 50983624248115, Int.ofNat 17892468458540, Int.negSucc 20154898573679,
    Int.negSucc 26528635869080, Int.negSucc 2743804835296, Int.ofNat 17239776661329, Int.ofNat 11259206693829, Int.negSucc 7218128339267, Int.negSucc 11580473746562, Int.ofNat 1575756993455, Int.ofNat 9230976408520,
    Int.ofNat 629071983995, Int.negSucc 7183885268923, Int.negSucc 660110659072, Int.ofNat 5785933516108, Int.negSucc 501485742015, Int.negSucc 4281562098264, Int.ofNat 1771620326659, Int.ofNat 2254542117519,
    Int.negSucc 2285184028085, Int.ofNat 109728873310, Int.ofNat 1299011721444, Int.negSucc 1222002858779, Int.ofNat 219791027326, Int.ofNat 413937370624, Int.negSucc 424091938786, Int.ofNat 257777133809,
    Int.negSucc 47138651957, Int.negSucc 45595566887, Int.ofNat 53398886784, Int.negSucc 42618105691, Int.ofNat 20249143452, Int.negSucc 10139800100, Int.ofNat 3428973430, Int.negSucc 1303536579,
    Int.ofNat 344630532, Int.negSucc 105018394, Int.ofNat 22517934, Int.negSucc 5604380, Int.ofNat 992778, Int.negSucc 200623, Int.ofNat 29664, Int.negSucc 4593
],
  [
    Int.negSucc 4651497466717379823783, Int.ofNat 15991097156100347613266, Int.negSucc 31978402467728796637806, Int.ofNat 47302314315796482384295, Int.negSucc 52020766845284781776060, Int.ofNat 42567388787623289333673, Int.negSucc 23931623479673020949053, Int.ofNat 5610444343865328143292,
    Int.ofNat 5261925424047717708165, Int.negSucc 7732961561043192414166, Int.ofNat 5432824809063978670679, Int.negSucc 2429864429981952560256, Int.ofNat 648360939772274864007, Int.negSucc 46426388903824556003, Int.negSucc 33520562912198351446, Int.ofNat 12354821358253715732,
    Int.negSucc 1983959603569012272, Int.ofNat 376440850464864318, Int.ofNat 24243984874473404, Int.negSucc 56490698410430003, Int.negSucc 18841330915107144, Int.ofNat 4477101690358482, Int.ofNat 6338742480440451, Int.ofNat 2181816630761711,
    Int.negSucc 560347310911288, Int.negSucc 1086142477396308, Int.negSucc 532940434893534, Int.ofNat 63381847973175, Int.ofNat 281403094293581, Int.ofNat 180489249318830, Int.negSucc 9185265700269, Int.negSucc 97608295285623,
    Int.negSucc 65378007789189, Int.ofNat 1319283268983, Int.ofNat 39153935411324, Int.ofNat 29655953058572, Int.negSucc 4393339942071, Int.negSucc 20829800633307, Int.negSucc 9903049391363, Int.ofNat 5275236028168,
    Int.ofNat 9565060884202, Int.ofNat 3274216756270, Int.negSucc 4601176135466, Int.negSucc 5441286218153, Int.ofNat 612926793036, Int.ofNat 4770237231593, Int.ofNat 1161419786149, Int.negSucc 3345255707672,
    Int.negSucc 1706253039301, Int.ofNat 2421287814029, Int.ofNat 1447147033500, Int.negSucc 1994711154344, Int.negSucc 594468819789, Int.ofNat 1505580949095, Int.negSucc 295957184025, Int.negSucc 882774835340,
    Int.ofNat 877803435165, Int.ofNat 139128030036, Int.negSucc 707608187005, Int.ofNat 343967121898, Int.negSucc 1715361782, Int.negSucc 173244246502, Int.ofNat 206151955620, Int.negSucc 69681887660,
    Int.ofNat 8255484048, Int.ofNat 20828095548, Int.negSucc 27910840767, Int.ofNat 13516417960, Int.negSucc 9315363002, Int.ofNat 2861046423, Int.negSucc 1472819176, Int.ofNat 334817963,
    Int.negSucc 139106557, Int.ofNat 24512936, Int.negSucc 8436227, Int.ofNat 1173264, Int.negSucc 332149, Int.ofNat 36743, Int.negSucc 7826, Int.ofNat 698
],
  [
    Int.ofNat 117378171585012778686385, Int.negSucc 229888917584434236399884, Int.ofNat 205930211416683831373646, Int.negSucc 149490611835825288538722, Int.ofNat 67958106309162433916957, Int.ofNat 8014663926260944885999, Int.negSucc 48632409744604932431687, Int.ofNat 48514537470046198760606,
    Int.negSucc 26102477301491508771173, Int.ofNat 4228612512226290979006, Int.ofNat 6100239716629335785083, Int.negSucc 6682832513034231645107, Int.ofNat 3766778764005846248785, Int.negSucc 1382264139872514644754, Int.ofNat 334269835329328439946, Int.negSucc 49986764872216104025,
    Int.ofNat 3796256432732552058, Int.ofNat 295277639139711346, Int.negSucc 156557189455018332, Int.negSucc 42355120842089915, Int.ofNat 1182494096030711, Int.ofNat 9576269447441880, Int.ofNat 6890716674820425, Int.ofNat 1352998426287742,
    Int.negSucc 1960504087153185, Int.negSucc 1913255713230941, Int.negSucc 385504665029388, Int.ofNat 613661681409898, Int.ofNat 578893214525976, Int.ofNat 93473207097013, Int.negSucc 220656787363528, Int.negSucc 191955856744132,
    Int.negSucc 17037542667435, Int.ofNat 83307302256344, Int.ofNat 68243579678889, Int.ofNat 4006098670524, Int.negSucc 38131965620246, Int.negSucc 28346413938481, Int.ofNat 4778168275054, Int.ofNat 19867123122350,
    Int.ofNat 9407722590759, Int.negSucc 6404293046942, Int.negSucc 10249729824664, Int.negSucc 1576299844547, Int.ofNat 6742923454028, Int.ofNat 4172532414588, Int.negSucc 3443862910147, Int.negSucc 4241955523609,
    Int.ofNat 1763098100770, Int.ofNat 3370460193913, Int.negSucc 1291330181027, Int.negSucc 2220738534624, Int.ofNat 1291860295358, Int.ofNat 1163123169008, Int.negSucc 1450556114319, Int.negSucc 137334936514,
    Int.ofNat 1245950323080, Int.negSucc 588300912454, Int.negSucc 396776793595, Int.ofNat 490497835086, Int.negSucc 270549192587, Int.negSucc 8217124732, Int.ofNat 175203766525, Int.negSucc 104522751061,
    Int.ofNat 47477837004, Int.negSucc 2922462259, Int.negSucc 18693858077, Int.ofNat 11654825526, Int.negSucc 9673821561, Int.ofNat 3539524767, Int.negSucc 1862659514, Int.ofNat 521482844,
    Int.negSucc 205622358, Int.ofNat 47001623, Int.negSucc 14599103, Int.ofNat 2812470, Int.negSucc 697628, Int.ofNat 116087, Int.negSucc 22643, Int.ofNat 3375
],
  [
    Int.negSucc 157426938114413077317050, Int.ofNat 297639129746534104691636, Int.negSucc 239348414676421828485212, Int.ofNat 136745614739976817734027, Int.negSucc 15197475944687730088078, Int.negSucc 77335316193140707940539, Int.ofNat 106722364076948671375310, Int.negSucc 79326808399034075021154,
    Int.ofNat 31309079009174778199001, Int.ofNat 3846171818714239013610, Int.negSucc 15737548705687159780103, Int.ofNat 12637985837889339589209, Int.negSucc 6142336486624381724383, Int.ofNat 1975224420511727360072, Int.negSucc 405489294346755692656, Int.ofNat 47141416861460997528,
    Int.negSucc 1853615581588011149, Int.negSucc 847748604895231700, Int.ofNat 206686010008076086, Int.ofNat 133537599393413931, Int.ofNat 13523995497672302, Int.negSucc 21768087590477940, Int.negSucc 17119649696332068, Int.negSucc 3789077357195865,
    Int.ofNat 3896276285546599, Int.ofNat 4063433762008769, Int.ofNat 1035434858412604, Int.negSucc 1091478276448389, Int.negSucc 1186992835123713, Int.negSucc 280903340037494, Int.ofNat 372064924482778, Int.ofNat 389702378417224,
    Int.ofNat 81307843195806, Int.negSucc 145743132856528, Int.negSucc 140417375190859, Int.negSucc 18626372672765, Int.ofNat 61045625797372, Int.ofNat 54056822298657, Int.ofNat 3645026634479, Int.negSucc 31996054232478,
    Int.negSucc 24562094941166, Int.ofNat 6425358142348, Int.ofNat 21038126404926, Int.ofNat 6724559647585, Int.negSucc 12166457830467, Int.negSucc 10022387905175, Int.ofNat 5661670907950, Int.ofNat 9154243296990,
    Int.negSucc 2580204112718, Int.negSucc 7364257339388, Int.ofNat 1901695607844, Int.ofNat 5505277692465, Int.negSucc 2282880258389, Int.negSucc 3573482804735, Int.ofNat 2748727367037, Int.ofNat 1341125669842,
    Int.negSucc 2403128337342, Int.ofNat 747050281056, Int.ofNat 865767877791, Int.negSucc 1222419779293, Int.ofNat 448996740674, Int.ofNat 226587317204, Int.negSucc 350053801327, Int.ofNat 260530942835,
    Int.negSucc 78764269070, Int.negSucc 20101502644, Int.ofNat 38903141906, Int.negSucc 36207482064, Int.ofNat 18280200208, Int.negSucc 9524044853, Int.ofNat 3383320197, Int.negSucc 1299359909,
    Int.ofNat 362487293, Int.negSucc 109869568, Int.ofNat 25065984, Int.negSucc 6146665, Int.ofNat 1170131, Int.negSucc 232598, Int.ofNat 37373, Int.negSucc 5833
],
  [
    Int.ofNat 86302393693895605206550, Int.negSucc 154460867822280176625595, Int.ofNat 99751401106169928743620, Int.negSucc 16806235851617134460955, Int.negSucc 66379381731950870045343, Int.ofNat 113370038751338947959065, Int.negSucc 107004802015117216375672, Int.ofNat 63179886029680316183784,
    Int.negSucc 15361876403053891339540, Int.negSucc 12438978134215375826425, Int.ofNat 17827622166280559366653, Int.negSucc 11838807371870289179673, Int.ofNat 5047436926924764698973, Int.negSucc 1398997650266773731397, Int.ofNat 227237428531636403075, Int.negSucc 16593004364698202336,
    Int.ofNat 104224601077169621, Int.ofNat 724552296534250638, Int.negSucc 152057131012071562, Int.negSucc 173144058484120442, Int.negSucc 22854517177789000, Int.ofNat 26734338491982703, Int.ofNat 20076020982930411, Int.ofNat 4103518772304034,
    Int.negSucc 4314581705489650, Int.negSucc 4376267131695472, Int.negSucc 1119771528252699, Int.ofNat 1126788474826821, Int.ofNat 1246290310939770, Int.ofNat 317739389122413, Int.negSucc 378983673309857, Int.negSucc 408965641704880,
    Int.negSucc 90537665895298, Int.ofNat 142715549741693, Int.ofNat 148979337988450, Int.ofNat 28349121627004, Int.negSucc 65584091102843, Int.negSucc 61133517739593, Int.negSucc 2176060855846, Int.ofNat 34827126927277,
    Int.ofNat 24545890675200, Int.negSucc 6664327721592, Int.negSucc 21090412176373, Int.negSucc 7522024499714, Int.ofNat 11813145898549, Int.ofNat 10961560411928, Int.negSucc 5030313141904, Int.negSucc 9784363243839,
    Int.ofNat 1790503890120, Int.ofNat 7705932155205, Int.negSucc 1181439617816, Int.negSucc 5629180662240, Int.ofNat 1870074667215, Int.ofNat 3450981534571, Int.negSucc 2675136566240, Int.negSucc 1126973115527,
    Int.ofNat 2595629791969, Int.negSucc 813673254561, Int.negSucc 1086106337554, Int.ofNat 1147953723700, Int.negSucc 427427314904, Int.negSucc 188187338506, Int.ofNat 408434009742, Int.negSucc 241007265036,
    Int.ofNat 78107683740, Int.ofNat 15844470286, Int.negSucc 46929310694, Int.ofNat 32332396381, Int.negSucc 20628215846, Int.ofNat 8535362644, Int.negSucc 3708295121, Int.ofNat 1160257469,
    Int.negSucc 387423480, Int.ofNat 97442018, Int.negSucc 26035153, Int.ofNat 5404782, Int.negSucc 1169383, Int.ofNat 202891, Int.negSucc 35045, Int.ofNat 5094
],
  [
    Int.ofNat 13874773033503494794897, Int.negSucc 35313023058151576611253, Int.ofNat 55086587344948286226556, Int.negSucc 77691838184999490356927, Int.ofNat 89203953968553770041462, Int.negSucc 79442915469263384046106, Int.ofNat 50765675189568467314848, Int.negSucc 17258496554766541106000,
    Int.negSucc 6187969186396943367811, Int.ofNat 14185940614660344037733, Int.negSucc 11451914198517692619091, Int.ofNat 5794789617110087522302, Int.negSucc 1889030654021529895939, Int.ofNat 338053702913416740913, Int.negSucc 10197171876507977156, Int.negSucc 3289508942276534124,
    Int.negSucc 899824548792488896, Int.negSucc 438204690247113771, Int.ofNat 92703604919804701, Int.ofNat 153750105962129559, Int.ofNat 28517790641653834, Int.negSucc 22455071311074831, Int.negSucc 16719159771321896, Int.negSucc 3055200205716004,
    Int.ofNat 3275660555623068, Int.ofNat 3150746085433563, Int.ofNat 808483175725433, Int.negSucc 769612199697009, Int.negSucc 865048098509053, Int.negSucc 228695499221848, Int.ofNat 247414021288353, Int.ofNat 279936032871261,
    Int.ofNat 68554344899740, Int.negSucc 97354263656819, Int.negSucc 99071218184609, Int.negSucc 16787838628011, Int.ofNat 39333927325932, Int.ofNat 38387427775252, Int.ofNat 5008870781063, Int.negSucc 21419360926793,
    Int.negSucc 17956925968949, Int.ofNat 3677059750028, Int.ofNat 14462834895389, Int.ofNat 5025875550349, Int.negSucc 8018209546645, Int.negSucc 7010468206472, Int.ofNat 3649373547544, Int.ofNat 6181994386348,
    Int.negSucc 1586103742869, Int.negSucc 4964482186745, Int.ofNat 1203429924988, Int.ofNat 3795114564295, Int.negSucc 1610162121031, Int.negSucc 2446090778991, Int.ofNat 1908038947436, Int.ofNat 906627894100,
    Int.negSucc 1558374121890, Int.ofNat 463088060898, Int.ofNat 514905753666, Int.negSucc 783397841851, Int.ofNat 293824038352, Int.ofNat 152058526829, Int.negSucc 209522900011, Int.ofNat 162907881346,
    Int.negSucc 49336538051, Int.negSucc 13655923303, Int.ofNat 22131405614, Int.negSucc 22278682101, Int.ofNat 10459193433, Int.negSucc 5684438900, Int.ofNat 1902489825, Int.negSucc 750376867,
    Int.ofNat 198125734, Int.negSucc 60879328, Int.ofNat 13153814, Int.negSucc 3222108, Int.ofNat 579601, Int.negSucc 112438, Int.ofNat 16978, Int.negSucc 2434
]
]

private def st_LL_bx0_p1 : List (List Int) := [
  [
    Int.negSucc 51464995823417888987348, Int.ofNat 100168793826093604952651, Int.negSucc 89936305240054400550504, Int.ofNat 69393243787967207835642, Int.negSucc 40329908712104678668896, Int.ofNat 10684783846584293885694, Int.ofNat 10127848480565055421237, Int.negSucc 17661786746858208542849,
    Int.ofNat 14660987340446630676737, Int.negSucc 7706345010547578868890, Int.ofNat 2150389759484808931653, Int.ofNat 311646223710692708399, Int.negSucc 647504808822987974637, Int.ofNat 317796878943888271131, Int.negSucc 72714345351883674218, Int.ofNat 2632445171554764070,
    Int.ofNat 943010725181714718, Int.ofNat 605990942937143897, Int.ofNat 16802734778413108, Int.negSucc 113863776646281569, Int.negSucc 35681447845637008, Int.ofNat 11246773918286793, Int.ofNat 11223354200225070, Int.ofNat 2359708909490770,
    Int.negSucc 1551322531597748, Int.negSucc 1582742110299076, Int.negSucc 482770911640329, Int.ofNat 280165314922708, Int.ofNat 392552951537567, Int.ofNat 141652499842688, Int.negSucc 90633011664697, Int.negSucc 125825476209473,
    Int.negSucc 40296491914239, Int.ofNat 34274527977833, Int.ofNat 47342491001585, Int.ofNat 13274269652331, Int.negSucc 19784636111778, Int.negSucc 18975141421583, Int.negSucc 57264927245, Int.ofNat 9791015959805,
    Int.ofNat 6483771724863, Int.negSucc 1592234354640, Int.negSucc 5555316947068, Int.negSucc 2333700855652, Int.ofNat 3037205950762, Int.ofNat 3228922615018, Int.negSucc 1236521939049, Int.negSucc 2776244212986,
    Int.ofNat 312716560941, Int.ofNat 2150455818199, Int.negSucc 165479314894, Int.negSucc 1511321764922, Int.ofNat 449284267730, Int.ofNat 741043267159, Int.negSucc 682703372497, Int.negSucc 32225546966,
    Int.ofNat 621343542346, Int.negSucc 321751412856, Int.negSucc 235391509993, Int.ofNat 211430459797, Int.negSucc 101338666098, Int.ofNat 14122380480, Int.ofNat 82798033026, Int.negSucc 38375063827,
    Int.ofNat 16746577085, Int.negSucc 3993785511, Int.negSucc 8236237251, Int.ofNat 2582212930, Int.negSucc 3519805241, Int.ofNat 806222399, Int.negSucc 585945683, Int.ofNat 106438723,
    Int.negSucc 54369099, Int.ofNat 7862027, Int.negSucc 3030023, Int.ofNat 337808, Int.negSucc 97111, Int.ofNat 7384, Int.negSucc 1091, Int.negSucc 6
],
  [
    Int.ofNat 28284961201178746735921, Int.negSucc 51291933308634914694194, Int.ofNat 35384370368065280032239, Int.negSucc 11001671074732637562035, Int.negSucc 14434401661535827937514, Int.ofNat 30774254062694647495646, Int.negSucc 32313744292339607333471, Int.ofNat 22103195273688313037694,
    Int.negSucc 8801678219867597665366, Int.negSucc 316419823053616837318, Int.ofNat 3404039390213423476997, Int.negSucc 2757766910913853569929, Int.ofNat 1272390733447338658015, Int.negSucc 351195489257148445906, Int.ofNat 44810358112859534194, Int.ofNat 230201342676163818,
    Int.ofNat 1274966040051503273, Int.negSucc 547668920964279251, Int.negSucc 260912450788049666, Int.ofNat 48439244709297211, Int.ofNat 49314769209456627, Int.ofNat 3960889874525184, Int.negSucc 6668915536233756, Int.negSucc 3012931991223136,
    Int.negSucc 149358896991712, Int.ofNat 566079661154714, Int.ofNat 437380060954909, Int.ofNat 113578456872077, Int.negSucc 101000501640933, Int.negSucc 120993112060643, Int.negSucc 36621991127941, Int.ofNat 36416295383154,
    Int.ofNat 39151205950374, Int.ofNat 5152731564137, Int.negSucc 12167393451089, Int.negSucc 11239175669535, Int.negSucc 3458273242228, Int.ofNat 5714900259955, Int.ofNat 6189823743528, Int.negSucc 748567178350,
    Int.negSucc 3955770435886, Int.negSucc 1080117174649, Int.ofNat 1538803653487, Int.ofNat 1165709513445, Int.negSucc 343262666164, Int.negSucc 768670846509, Int.ofNat 48896151125, Int.ofNat 403376500688,
    Int.negSucc 35852499218, Int.negSucc 312410563575, Int.ofNat 173063100399, Int.ofNat 323827328942, Int.negSucc 333900609215, Int.negSucc 236823822252, Int.ofNat 282653639579, Int.ofNat 100170228605,
    Int.negSucc 30266247088, Int.negSucc 479399442, Int.negSucc 131614055708, Int.negSucc 15574443518, Int.ofNat 40301103806, Int.negSucc 559690098, Int.ofNat 42644507992, Int.negSucc 3229752380,
    Int.negSucc 2385927490, Int.ofNat 1038080029, Int.negSucc 7910688086, Int.ofNat 1576795571, Int.negSucc 2671192416, Int.ofNat 529943167, Int.negSucc 465934959, Int.ofNat 91712648,
    Int.negSucc 50745158, Int.ofNat 9738336, Int.negSucc 3700554, Int.ofNat 681774, Int.negSucc 185809, Int.ofNat 32648, Int.negSucc 6431, Int.ofNat 1099
],
  [
    Int.ofNat 1374526640642047882949, Int.negSucc 5323916040759650668264, Int.ofNat 12461483834265223813460, Int.negSucc 21696011135588551078691, Int.ofNat 28382052820088769913423, Int.negSucc 28126882977721300060527, Int.ofNat 20411377320080991274353, Int.negSucc 9352405627247572422723,
    Int.ofNat 416629611194385547863, Int.ofNat 3589665537454292014424, Int.negSucc 3541099236839628657616, Int.ofNat 1962152985622387872507, Int.negSucc 678974027169518411542, Int.ofNat 128580525640195450760, Int.negSucc 7972863854202002329, Int.ofNat 2943456122097431287,
    Int.negSucc 2251611748043819994, Int.negSucc 293397108224876426, Int.ofNat 380998785042484256, Int.ofNat 78602458915596044, Int.negSucc 50708511814821900, Int.negSucc 22135149861746506, Int.ofNat 2179314194822456, Int.ofNat 4528665746131723,
    Int.ofNat 1662397883052318, Int.negSucc 148899316555314, Int.negSucc 619447230191955, Int.negSucc 374012473855453, Int.ofNat 11533481426130, Int.ofNat 171347495904374, Int.ofNat 99408664342607, Int.negSucc 13966101950535,
    Int.negSucc 56530394445767, Int.negSucc 28603668460856, Int.ofNat 13170611459594, Int.ofNat 20051800158682, Int.ofNat 3584215284002, Int.negSucc 5641815167441, Int.negSucc 4955089171490, Int.negSucc 1519043790094,
    Int.ofNat 2370302245959, Int.ofNat 2932856623091, Int.negSucc 251108240182, Int.negSucc 2339227930851, Int.negSucc 673746181056, Int.ofNat 1531105719947, Int.ofNat 864516974811, Int.negSucc 932944198640,
    Int.negSucc 836542658094, Int.ofNat 642181347418, Int.ofNat 659184857556, Int.negSucc 460907958173, Int.negSucc 369968164647, Int.ofNat 206308848051, Int.ofNat 104425130277, Int.ofNat 37606332515,
    Int.ofNat 58911394206, Int.negSucc 87452183763, Int.negSucc 75691121756, Int.negSucc 25209365528, Int.ofNat 22742128617, Int.ofNat 43399386555, Int.ofNat 1448518332, Int.ofNat 14536293697,
    Int.negSucc 4242163732, Int.negSucc 6707817704, Int.ofNat 939725255, Int.negSucc 4541338147, Int.ofNat 972574850, Int.negSucc 1104466962, Int.ofNat 242938785, Int.negSucc 151796537,
    Int.ofNat 32130136, Int.negSucc 13294205, Int.ofNat 2637759, Int.negSucc 779007, Int.ofNat 143272, Int.negSucc 31020, Int.ofNat 5330, Int.negSucc 827
],
  [
    Int.negSucc 9602564375729177939240, Int.ofNat 19160683279148614091522, Int.negSucc 18707622743647940751265, Int.ofNat 17069026948158566501590, Int.negSucc 13588881362088661066208, Int.ofNat 8484604820855360408146, Int.negSucc 3087108536874931652490, Int.negSucc 894650868408535564935,
    Int.ofNat 2549920804091246238949, Int.negSucc 2283712139305294932595, Int.ofNat 1254826938364874189601, Int.negSucc 415118924469449936285, Int.ofNat 49017212587493766079, Int.ofNat 15388659906402912435, Int.negSucc 544754650081929553, Int.negSucc 4319163577756273880,
    Int.ofNat 357921169900288902, Int.ofNat 947511017107221307, Int.negSucc 105194431029626567, Int.negSucc 187080823553146547, Int.ofNat 7625219431309420, Int.ofNat 35073041616299513, Int.ofNat 5615701022210145, Int.negSucc 5077241852055551,
    Int.negSucc 3108600661732712, Int.negSucc 209491878425337, Int.ofNat 821522217667722, Int.ofNat 560216297716544, Int.ofNat 17735136689730, Int.negSucc 230611101510430, Int.negSucc 149307331918449, Int.ofNat 20280073405298,
    Int.ofNat 80866512772433, Int.ofNat 39091829485606, Int.negSucc 13104141189469, Int.negSucc 30725494690446, Int.negSucc 13485791199350, Int.ofNat 10817116195114, Int.ofNat 13910489403648, Int.ofNat 1017478410132,
    Int.negSucc 7081908139595, Int.negSucc 4291441229755, Int.ofNat 1678956972208, Int.ofNat 3632027408661, Int.ofNat 748993443958, Int.negSucc 2221024900542, Int.negSucc 1270159872213, Int.ofNat 1204891956040,
    Int.ofNat 1084906177787, Int.negSucc 815895654063, Int.negSucc 640167306362, Int.ofNat 770632820749, Int.ofNat 124457583794, Int.negSucc 721637716877, Int.ofNat 235581613710, Int.ofNat 503367848079,
    Int.negSucc 285127321156, Int.negSucc 126772934182, Int.ofNat 90578705524, Int.negSucc 108694179175, Int.ofNat 35570998309, Int.ofNat 60848150140, Int.negSucc 11869420524, Int.ofNat 14569171630,
    Int.negSucc 4311669572, Int.negSucc 5798021625, Int.negSucc 989282754, Int.negSucc 2296306810, Int.negSucc 346144170, Int.negSucc 296768905, Int.negSucc 81689432, Int.negSucc 13419870,
    Int.negSucc 11031138, Int.ofNat 698898, Int.negSucc 905975, Int.ofNat 128382, Int.negSucc 47296, Int.ofNat 8146, Int.negSucc 1593, Int.ofNat 320
],
  [
    Int.ofNat 4629243283231620618263, Int.negSucc 8523074928536564198250, Int.ofNat 6317729355454845258001, Int.negSucc 2930855912311690026003, Int.negSucc 688434641689841077176, Int.ofNat 3221696327168975387825, Int.negSucc 3855251594518746869971, Int.ofNat 2858331292552461320927,
    Int.negSucc 1273075372854202919472, Int.ofNat 75081214993456166944, Int.ofNat 392486491646515181892, Int.negSucc 349045073403559800623, Int.ofNat 160939870548516919454, Int.negSucc 37028841005573497900, Int.negSucc 298137837851895819, Int.ofNat 745014547583124534,
    Int.ofNat 1454808900876130575, Int.negSucc 515150650495884167, Int.negSucc 289427885572934136, Int.ofNat 135089597508537838, Int.ofNat 61361960887075795, Int.negSucc 25452038795976900, Int.negSucc 15761412186346532, Int.ofNat 2308526475914127,
    Int.ofNat 4192315192370151, Int.ofNat 983198609099911, Int.negSucc 772047261429073, Int.negSucc 734962852165081, Int.negSucc 106260549679299, Int.ofNat 245460251431851, Int.ofNat 188251655466926, Int.negSucc 1347685625949,
    Int.negSucc 94180875811110, Int.negSucc 54153825477567, Int.ofNat 17584167539911, Int.ofNat 35239159565140, Int.ofNat 11838080623432, Int.negSucc 9304915306136, Int.negSucc 13261025416119, Int.negSucc 3851970172658,
    Int.ofNat 6808954002247, Int.ofNat 6623614745610, Int.negSucc 1475948093009, Int.negSucc 5351138460449, Int.negSucc 1065738522463, Int.ofNat 3566431349031, Int.ofNat 1755721854793, Int.negSucc 2297231428648,
    Int.negSucc 1716351596932, Int.ofNat 1687330869039, Int.ofNat 1339382785730, Int.negSucc 1408300693343, Int.negSucc 740391977786, Int.ofNat 1068905711723, Int.ofNat 82853901078, Int.negSucc 535348960486,
    Int.ofNat 387851116931, Int.negSucc 7968962195, Int.negSucc 352884407905, Int.ofNat 180636676653, Int.ofNat 22434753431, Int.negSucc 43191741450, Int.ofNat 76396157464, Int.negSucc 26812886141,
    Int.negSucc 618103228, Int.ofNat 2452831130, Int.negSucc 8848212249, Int.ofNat 2648932526, Int.negSucc 2410410866, Int.ofNat 551488971, Int.negSucc 319438827, Int.ofNat 60377438,
    Int.negSucc 25289441, Int.ofNat 4114269, Int.negSucc 1281078, Int.ofNat 187875, Int.negSucc 41979, Int.ofNat 5974, Int.negSucc 779, Int.ofNat 126
],
  [
    Int.ofNat 29450512421671803432, Int.negSucc 470495730147830004715, Int.ofNat 1622919004568256843928, Int.negSucc 3127230956266856908057, Int.ofNat 4207792282345208622855, Int.negSucc 4125931338686733130380, Int.ofNat 2819399799000288279027, Int.negSucc 1018515759819605267272,
    Int.negSucc 351582931939811294825, Int.ofNat 861341757257129490782, Int.negSucc 714689107292679459508, Int.ofNat 366302925902708212871, Int.negSucc 117815128808767568380, Int.ofNat 20051596521066960408, Int.negSucc 2160406958800886805, Int.ofNat 2212919511982008484,
    Int.negSucc 1012467036192720591, Int.negSucc 331413116531961607, Int.ofNat 323493648096369610, Int.ofNat 43903286695827061, Int.negSucc 82636410301144373, Int.negSucc 8649854045562578, Int.ofNat 18941808358336581, Int.ofNat 4175005083549749,
    Int.negSucc 3762083412537786, Int.negSucc 2125575671053182, Int.ofNat 310139503170200, Int.ofNat 829338233332029, Int.ofNat 294412333604229, Int.negSucc 188950210670422, Int.negSucc 232151957704500, Int.negSucc 39284549016144,
    Int.ofNat 86532656892543, Int.ofNat 71491055332119, Int.negSucc 569291696195, Int.negSucc 41372965969632, Int.negSucc 23797021479953, Int.ofNat 10813876521617, Int.ofNat 18565781950691, Int.ofNat 4159914613267,
    Int.negSucc 7868333019207, Int.negSucc 7187856174902, Int.ofNat 712405294920, Int.ofNat 5445774345826, Int.ofNat 2209398268327, Int.negSucc 3161681056788, Int.negSucc 2655182817884, Int.ofNat 1652043304457,
    Int.ofNat 2229698592932, Int.negSucc 1081755113639, Int.negSucc 1511261705510, Int.ofNat 1064551202698, Int.ofNat 655457403279, Int.negSucc 1103794884667, Int.ofNat 116348864142, Int.ofNat 863107216669,
    Int.negSucc 499189401622, Int.negSucc 261425803599, Int.ofNat 314566315113, Int.negSucc 188951118080, Int.ofNat 22115506752, Int.ofNat 121313290660, Int.negSucc 66989153994, Int.ofNat 31661800001,
    Int.negSucc 5345608007, Int.negSucc 12678321057, Int.ofNat 6219105205, Int.negSucc 6212896598, Int.ofNat 1993151473, Int.negSucc 1132414499, Int.ofNat 291485618, Int.negSucc 117243396,
    Int.ofNat 25565266, Int.negSucc 7738602, Int.ofNat 1475520, Int.negSucc 341232, Int.ofNat 58375, Int.negSucc 10006, Int.ofNat 1575, Int.negSucc 166
],
  [
    Int.negSucc 955473657613133243636, Int.ofNat 1992841907184789741547, Int.negSucc 2194588753668605254175, Int.ofNat 2345162459236730437885, Int.negSucc 2166177527444372619544, Int.ofNat 1491711232842342956263, Int.negSucc 496391327697215389661, Int.negSucc 381369483744646629133,
    Int.ofNat 790385569505939524281, Int.negSucc 722358014942423754709, Int.ofNat 432851313370811727148, Int.negSucc 176818893173707615804, Int.ofNat 47626998239916879664, Int.negSucc 9689051385728534811, Int.ofNat 3710099012585777680, Int.negSucc 1520123852011591957,
    Int.negSucc 307924903872273889, Int.ofNat 523818355658731763, Int.negSucc 19275341550522732, Int.negSucc 147587733674081971, Int.ofNat 24814709425067382, Int.ofNat 37557024677691826, Int.negSucc 7310892120824268, Int.negSucc 10059444593481180,
    Int.ofNat 725077708546883, Int.ofNat 2881975940725139, Int.ofNat 592419375574872, Int.negSucc 718894538363337, Int.negSucc 513021376928204, Int.ofNat 41498420539026, Int.ofNat 242811808661224, Int.ofNat 109696163246220,
    Int.negSucc 59313786755511, Int.negSucc 83790065858666, Int.negSucc 17020231154323, Int.ofNat 30024558299921, Int.ofNat 28312722479158, Int.ofNat 1957989235299, Int.negSucc 16643092786108, Int.negSucc 11179050808158,
    Int.ofNat 4838489591401, Int.ofNat 9445943237988, Int.ofNat 1297423940571, Int.negSucc 5604800377166, Int.negSucc 3119851419675, Int.ofNat 2904155122403, Int.ofNat 3004717723976, Int.negSucc 1543977525932,
    Int.negSucc 2489809518370, Int.ofNat 1153833673497, Int.ofNat 1930648807846, Int.negSucc 1209958332794, Int.negSucc 1245108458947, Int.ofNat 1188079010946, Int.ofNat 437990650276, Int.negSucc 804319370520,
    Int.ofNat 276481188960, Int.ofNat 161727374328, Int.negSucc 417174447789, Int.ofNat 188019386083, Int.ofNat 73298740683, Int.negSucc 83493960348, Int.ofNat 83894392617, Int.negSucc 28874810397,
    Int.negSucc 6308717669, Int.ofNat 7021590670, Int.negSucc 10787903694, Int.ofNat 4142658237, Int.negSucc 2689652655, Int.ofNat 789127455, Int.negSucc 345312145, Int.ofNat 84111143,
    Int.negSucc 27323790, Int.ofNat 5727852, Int.negSucc 1426895, Int.ofNat 263382, Int.negSucc 50182, Int.ofNat 8282, Int.negSucc 1113, Int.ofNat 163
],
  [
    Int.ofNat 342013289017970939187, Int.negSucc 665106509813770227549, Int.ofNat 600417420292348254471, Int.negSucc 460128747327006950773, Int.ofNat 209361257091359043271, Int.ofNat 129091641711498810170, Int.negSucc 440411489421743762405, Int.ofNat 587544991957484848214,
    Int.negSucc 527830661481795381852, Int.ofNat 344886559392927530757, Int.negSucc 164666998016766628497, Int.ofNat 56933787868904052419, Int.negSucc 15751116177978080447, Int.ofNat 5304540855727243265, Int.negSucc 1857378216619371847, Int.negSucc 246880727945787664,
    Int.ofNat 647795194793372195, Int.negSucc 97286869373367990, Int.negSucc 197795735400361981, Int.ofNat 77918863662630384, Int.ofNat 47632209527440964, Int.negSucc 30157981317134079, Int.negSucc 11639809385413099, Int.ofNat 8934557391402848,
    Int.ofNat 3814402981586103, Int.negSucc 2130556369259022, Int.negSucc 1596817878200094, Int.ofNat 246424735601621, Int.ofNat 653918783793190, Int.ofNat 166857684972137, Int.negSucc 196483693044864, Int.negSucc 168694598166759,
    Int.ofNat 4741555100864, Int.ofNat 87782802079912, Int.ofNat 43649351561032, Int.negSucc 24193658110554, Int.negSucc 33908042533787, Int.negSucc 5082472527912, Int.ofNat 14023306419849, Int.ofNat 11385984508410,
    Int.negSucc 1171585974874, Int.negSucc 8405135859069, Int.negSucc 3945015199544, Int.ofNat 4214332440602, Int.ofNat 4754208187464, Int.negSucc 1482954940571, Int.negSucc 3964509794316, Int.ofNat 200426437592,
    Int.ofNat 3019700572723, Int.ofNat 38153328467, Int.negSucc 2178332270650, Int.ofNat 303168835475, Int.ofNat 1285303159552, Int.negSucc 736359224111, Int.negSucc 360852766342, Int.ofNat 858467304963,
    Int.negSucc 304696370365, Int.negSucc 425487515359, Int.ofNat 345339841738, Int.negSucc 95171677306, Int.negSucc 35663627303, Int.ofNat 130127082258, Int.negSucc 62844891402, Int.ofNat 16319446203,
    Int.ofNat 1391904359, Int.negSucc 14309928532, Int.ofNat 6604319213, Int.negSucc 5247353545, Int.ofNat 1698537342, Int.negSucc 834487346, Int.ofNat 219077139, Int.negSucc 77809450,
    Int.ofNat 17356034, Int.negSucc 4682201, Int.ofNat 910752, Int.negSucc 188741, Int.ofNat 32536, Int.negSucc 4974, Int.ofNat 764, Int.negSucc 65
]
]

private def st_LL_bx0_p2 : List (List Int) := [
  [
    Int.ofNat 99853484462318772832, Int.negSucc 213199385952622201460, Int.ofNat 251392559323176314784, Int.negSucc 308380323940316843040, Int.ofNat 371738980686622381610, Int.negSucc 415690863470893337925, Int.ofNat 407818711717369003920, Int.negSucc 335153451244153224996,
    Int.ofNat 222348746581137859654, Int.negSucc 115455384568398084840, Int.ofNat 46287562781594717961, Int.negSucc 15401520444225087376, Int.ofNat 5382035217662061099, Int.negSucc 1739634891345170617, Int.negSucc 214408398917898156, Int.ofNat 640929755725907683,
    Int.negSucc 131907528165304759, Int.negSucc 221939066827964788, Int.ofNat 126477552058648285, Int.ofNat 45821713795211290, Int.negSucc 56385906796959495, Int.negSucc 4748585127229517, Int.ofNat 19407331559502539, Int.ofNat 45257919523179,
    Int.negSucc 6198667014993277, Int.negSucc 379924503897400, Int.ofNat 1957428297815573, Int.ofNat 534029857564036, Int.negSucc 551141784274221, Int.negSucc 396555365129644, Int.ofNat 74091769401602, Int.ofNat 205537861142474,
    Int.ofNat 60341106222706, Int.negSucc 65712701704895, Int.negSucc 65850094024071, Int.negSucc 3026088019384, Int.ofNat 36089931115389, Int.ofNat 21150119836162, Int.negSucc 10198867681318, Int.negSucc 16913935537086,
    Int.negSucc 2472025105777, Int.ofNat 8428993545264, Int.ofNat 5725381887858, Int.negSucc 2612828611896, Int.negSucc 5025047181016, Int.ofNat 46388360884, Int.ofNat 3542296338649, Int.ofNat 645025835609,
    Int.negSucc 2539991379155, Int.negSucc 406277465296, Int.ofNat 2010427104623, Int.negSucc 215309484612, Int.negSucc 1540798121949, Int.ofNat 738765020482, Int.ofNat 871990538906, Int.negSucc 796566288317,
    Int.negSucc 57151946048, Int.ofNat 331178972068, Int.negSucc 336939273442, Int.ofNat 96105954136, Int.ofNat 128329402153, Int.negSucc 91520978085, Int.ofNat 58140558303, Int.negSucc 14620098112,
    Int.negSucc 13230712775, Int.ofNat 8363179923, Int.negSucc 8943909547, Int.ofNat 3203398761, Int.negSucc 1803405724, Int.ofNat 506832469, Int.negSucc 198401710, Int.ofNat 46678544,
    Int.negSucc 13660261, Int.ofNat 2776585, Int.negSucc 621366, Int.ofNat 111244, Int.negSucc 18679, Int.ofNat 2970, Int.negSucc 316, Int.ofNat 43
],
  [
    Int.negSucc 159644697094449659938, Int.ofNat 318923843254833655033, Int.negSucc 316225368748471310533, Int.ofNat 306981607477174832869, Int.negSucc 285489907575901747389, Int.ofNat 246601398942504427708, Int.negSucc 190278819061319976901, Int.ofNat 125746252405197743078,
    Int.negSucc 68483000548973592549, Int.ofNat 30112768799271636408, Int.negSucc 11148070067722348479, Int.ofNat 3968778258953645672, Int.negSucc 1164062089279899383, Int.negSucc 226987107161467035, Int.ofNat 511897637726124453, Int.negSucc 96434223729157388,
    Int.negSucc 221966889703137762, Int.ofNat 145863820069147106, Int.ofNat 40281863216105659, Int.negSucc 75997382112872825, Int.ofNat 7191201640482980, Int.ofNat 27578155973771103, Int.negSucc 8162342038918918, Int.negSucc 8880716389016727,
    Int.ofNat 3532372926733201, Int.ofNat 3091432237156358, Int.negSucc 1033570636456058, Int.negSucc 1240559104573246, Int.ofNat 121499573010756, Int.ofNat 511579993179663, Int.ofNat 124790116273557, Int.negSucc 175570188526405,
    Int.negSucc 130810497327351, Int.ofNat 26535940035012, Int.ofNat 73066196397897, Int.ofNat 22383502176982, Int.negSucc 23133878844465, Int.negSucc 25064719831773, Int.negSucc 1996917431876, Int.ofNat 14539281792761,
    Int.ofNat 8949749471037, Int.negSucc 5205067459867, Int.negSucc 8139707327079, Int.ofNat 219992170209, Int.ofNat 5715456549923, Int.ofNat 1556257597708, Int.negSucc 3754313905949, Int.negSucc 1864322140118,
    Int.ofNat 2668968172545, Int.ofNat 1519438298682, Int.negSucc 2117107565879, Int.negSucc 807394905263, Int.ofNat 1578112571234, Int.negSucc 10366568213, Int.negSucc 814358285747, Int.ofNat 589211007210,
    Int.ofNat 15997084903, Int.negSucc 503743591653, Int.ofNat 281231508623, Int.ofNat 30269361747, Int.negSucc 85492392476, Int.ofNat 111905873139, Int.negSucc 43260887261, Int.negSucc 1650678622,
    Int.ofNat 7097330899, Int.negSucc 13273918822, Int.ofNat 5384984210, Int.negSucc 3565721313, Int.ofNat 1077068185, Int.negSucc 468218530, Int.ofNat 116197883, Int.negSucc 36963065,
    Int.ofNat 7838967, Int.negSucc 1889635, Int.ofNat 350572, Int.negSucc 63771, Int.ofNat 10472, Int.negSucc 1292, Int.ofNat 185, Int.negSucc 4
],
  [
    Int.ofNat 90347441831644470076, Int.negSucc 177238148742927343244, Int.ofNat 166695624324997599620, Int.negSucc 148814053850413171339, Int.ofNat 123930731994975353861, Int.negSucc 93877102482092225310, Int.ofNat 62630632393174274183, Int.negSucc 35541549457046458733,
    Int.ofNat 16709263011807787757, Int.negSucc 6555457015263276129, Int.ofNat 2247667115497498524, Int.negSucc 528152544398796705, Int.negSucc 219587344322894825, Int.ofNat 315922164581371293, Int.negSucc 18916111734094770, Int.negSucc 197772256811423201,
    Int.ofNat 126474670616669298, Int.ofNat 40281863851802550, Int.negSucc 83096013442238942, Int.ofNat 16211557479210002, Int.ofNat 31660514454475463, Int.negSucc 17177227170791536, Int.negSucc 8766617241901799, Int.ofNat 8689343443621823,
    Int.ofNat 2281816128567114, Int.negSucc 3484896148411189, Int.negSucc 875115230656737, Int.ofNat 1261327248348931, Int.ofNat 512701683421432, Int.negSucc 394614892589073, Int.negSucc 315305007195415, Int.ofNat 65356462109793,
    Int.ofNat 167706462565785, Int.ofNat 39319106959966, Int.negSucc 67921308843319, Int.negSucc 49750694229472, Int.ofNat 13681815366642, Int.ofNat 30859593729860, Int.ofNat 7518456181498, Int.negSucc 12141194454700,
    Int.negSucc 10862428597662, Int.ofNat 1342969086937, Int.ofNat 7920487275296, Int.ofNat 2864476212136, Int.negSucc 4508367155959, Int.negSucc 3530655037004, Int.ofNat 2278006089021, Int.ofNat 2967977541554,
    Int.negSucc 1341532463178, Int.negSucc 2066460662762, Int.ofNat 1219279663993, Int.ofNat 1016197748276, Int.negSucc 1280162997453, Int.negSucc 28481459949, Int.ofNat 1060642728605, Int.negSucc 539967189129,
    Int.negSucc 388842712553, Int.ofNat 410259551984, Int.negSucc 180462674136, Int.negSucc 9511898489, Int.ofNat 151444289579, Int.negSucc 79762642254, Int.ofNat 27021127421, Int.negSucc 1042055523,
    Int.negSucc 16315066828, Int.ofNat 7916400674, Int.negSucc 6445351381, Int.ofNat 2111924236, Int.negSucc 1029920681, Int.ofNat 270506877, Int.negSucc 93830190, Int.ofNat 20789441,
    Int.negSucc 5396244, Int.ofNat 1037459, Int.negSucc 203092, Int.ofNat 34421, Int.negSucc 4758, Int.ofNat 709, Int.negSucc 36, Int.ofNat 1
],
  [
    Int.negSucc 34315768555249986234, Int.ofNat 66503822804191871745, Int.negSucc 60327284704382620898, Int.ofNat 50763491435384966439, Int.negSucc 39002655700965498948, Int.ofNat 26744134563200228162, Int.negSucc 15905091563175191090, Int.ofNat 7965383194450508749,
    Int.negSucc 3286782036082738680, Int.ofNat 1082227934521486319, Int.negSucc 189337104094833854, Int.negSucc 130898594015265491, Int.ofNat 124898272158830223, Int.ofNat 45672205629822196, Int.negSucc 147888295001356310, Int.ofNat 77962164432726964,
    Int.ofNat 45818800440248989, Int.negSucc 75997491713690581, Int.ofNat 16211482548867791, Int.ofNat 32708983809660809, Int.negSucc 22858621920682012, Int.negSucc 7070887968555273, Int.ofNat 13001211087382616, Int.negSucc 234761292502814,
    Int.negSucc 5598319379935480, Int.ofNat 818561512252084, Int.ofNat 2252281543062021, Int.negSucc 315362985130961, Int.negSucc 943034243065688, Int.negSucc 2354141859488, Int.ofNat 400771744005638, Int.ofNat 104887497271927,
    Int.negSucc 145456150990287, Int.negSucc 101987776205463, Int.ofNat 25911755739760, Int.ofNat 64350660806623, Int.ofNat 17171071789362, Int.negSucc 28063168747456, Int.negSucc 22365646215631, Int.ofNat 6055888779281,
    Int.ofNat 15017646426609, Int.ofNat 3041040935167, Int.negSucc 7487681638586, Int.negSucc 4982774888137, Int.ofNat 3099307528934, Int.ofNat 4270817378332, Int.negSucc 1211396818751, Int.negSucc 3250544893748,
    Int.ofNat 781070518659, Int.ofNat 2460159453820, Int.negSucc 1007362620604, Int.negSucc 1689561093355, Int.ofNat 1216502377735, Int.ofNat 784629699077, Int.negSucc 984862167196, Int.ofNat 114833220108,
    Int.ofNat 321433689297, Int.negSucc 437942950212, Int.ofNat 150955943461, Int.ofNat 131532476791, Int.negSucc 106569406654, Int.ofNat 75190648296, Int.negSucc 20405521366, Int.negSucc 14033252691,
    Int.ofNat 9617221329, Int.negSucc 10540765035, Int.ofNat 3801831454, Int.negSucc 2110724108, Int.ofNat 589569415, Int.negSucc 223989399, Int.ofNat 51971794, Int.negSucc 14538516,
    Int.ofNat 2899488, Int.negSucc 608709, Int.ofNat 106483, Int.negSucc 16146, Int.ofNat 2483, Int.negSucc 188, Int.ofNat 21, Int.ofNat 5
],
  [
    Int.ofNat 9928882783779832519, Int.negSucc 19042615215388813522, Int.ofNat 16740998763859913813, Int.negSucc 13367293986446404119, Int.ofNat 9540913087358543522, Int.negSucc 5949963800317019131, Int.ofNat 3149115846955915756, Int.negSucc 1366000275963207836,
    Int.ofNat 457225249885184489, Int.negSucc 86752122507249909, Int.negSucc 22705280947300231, Int.ofNat 3930101646255153, Int.ofNat 61370272035317899, Int.negSucc 82481301897239129, Int.ofNat 24766089481641901, Int.ofNat 47642094142148868,
    Int.negSucc 56386846310457750, Int.ofNat 7191065309707950, Int.ofNat 31660455329997220, Int.negSucc 22858626561750688, Int.negSucc 6133899196718379, Int.ofNat 15267433660048745, Int.negSucc 2861658339713837, Int.negSucc 6675487772453088,
    Int.ofNat 3115440141970931, Int.ofNat 2481551715718959, Int.negSucc 1703702606833525, Int.negSucc 987224029538212, Int.ofNat 725094912716638, Int.ofNat 485809516401179, Int.negSucc 247385433554675, Int.negSucc 269429149732614,
    Int.ofNat 44874094479014, Int.ofNat 137985855324556, Int.ofNat 25032896720870, Int.negSucc 54495605679192, Int.negSucc 35092347706866, Int.ofNat 10556813439684, Int.ofNat 24578001720887, Int.ofNat 6071268699107,
    Int.negSucc 12294427918246, Int.negSucc 9086350028824, Int.ofNat 4290613849388, Int.ofNat 7542431587691, Int.negSucc 512466955102, Int.negSucc 5350703490005, Int.negSucc 828657433227, Int.ofNat 3773418364734,
    Int.ofNat 918960360932, Int.negSucc 2759915086061, Int.negSucc 357617914477, Int.ofNat 1844681900724, Int.negSucc 376126788764, Int.negSucc 817640334994, Int.ofNat 824966768691, Int.negSucc 88705124815,
    Int.negSucc 576385065511, Int.ofNat 353431906578, Int.ofNat 6086715973, Int.negSucc 92440589162, Int.ofNat 133601669996, Int.negSucc 52925410401, Int.negSucc 320597529, Int.ofNat 8011751790,
    Int.negSucc 15278049146, Int.ofNat 6216589392, Int.negSucc 4018649867, Int.ofNat 1201081416, Int.negSucc 502798547, Int.ofNat 122497057, Int.negSucc 36988643, Int.ofNat 7660606,
    Int.negSucc 1721287, Int.ofNat 310772, Int.negSucc 51011, Int.ofNat 8087, Int.negSucc 770, Int.ofNat 102, Int.ofNat 9, Int.negSucc 2
],
  [
    Int.negSucc 2301738846552210466, Int.ofNat 4373143313860201345, Int.negSucc 3737070633995795471, Int.ofNat 2844381674803113112, Int.negSucc 1894382117255751109, Int.ofNat 1074478583105700996, Int.negSucc 499093894520402350, Int.ofNat 179073578830768923,
    Int.negSucc 45479001973393534, Int.ofNat 12064944204211959, Int.negSucc 19700296980087395, Int.ofNat 32668560485198581, Int.negSucc 24401731347536670, Int.negSucc 8955278139603494, Int.ofNat 37619680792429286, Int.negSucc 30166314515544182,
    Int.negSucc 4748247047766444, Int.ofNat 27578106702160516, Int.negSucc 17177219464724335, Int.negSucc 7070876798707017, Int.ofNat 15267437740261307, Int.negSucc 3955746071167563, Int.negSucc 6946883261406789, Int.ofNat 4963110728960331,
    Int.ofNat 2032543562666920, Int.negSucc 3036858187778619, Int.negSucc 416009661086430, Int.ofNat 1483769032512112, Int.ofNat 109134314024642, Int.negSucc 673033445444655, Int.negSucc 102721117747468, Int.ofNat 293442029403815,
    Int.ofNat 109178087667760, Int.negSucc 114012681243321, Int.negSucc 87312489076609, Int.ofNat 29993453901265, Int.ofNat 53311276145603, Int.ofNat 4190999665397, Int.negSucc 24726490784331, Int.negSucc 12853022068858,
    Int.ofNat 7438872205643, Int.ofNat 11131309418716, Int.ofNat 430766181465, Int.negSucc 7216780182262, Int.negSucc 2761202238535, Int.ofNat 4130301672175, Int.ofNat 2755613339699, Int.negSucc 2506887861731,
    Int.negSucc 1941154337185, Int.ofNat 1939114496783, Int.ofNat 834478252138, Int.negSucc 1696825059866, Int.ofNat 192531628135, Int.ofNat 1237876739957, Int.negSucc 714887157836, Int.negSucc 394751694718,
    Int.ofNat 479341744268, Int.negSucc 233566608522, Int.negSucc 2794533842, Int.ofNat 174758736913, Int.negSucc 93397681409, Int.ofNat 31281314333, Int.negSucc 748037970, Int.negSucc 18781784565,
    Int.ofNat 9056230164, Int.negSucc 7076286965, Int.ofNat 2281938912, Int.negSucc 1061192259, Int.ofNat 272327931, Int.negSucc 88968029, Int.ofNat 19160126, Int.negSucc 4603717,
    Int.ofNat 857794, Int.negSucc 151086, Int.ofNat 24673, Int.negSucc 2748, Int.ofNat 382, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 439953646420680815, Int.negSucc 828223286883198836, Int.ofNat 688521885774091465, Int.negSucc 500821997593938714, Int.ofNat 313993994271240603, Int.negSucc 166875583790473412, Int.ofNat 75076800343343788, Int.negSucc 30733840836338873,
    Int.ofNat 14486361374842132, Int.negSucc 9252233756757456, Int.ofNat 4799328448714564, Int.ofNat 3854419781481791, Int.negSucc 14958078824833488, Int.ofNat 18687162521953357, Int.negSucc 7254368376532715, Int.negSucc 11648453111396813,
    Int.ofNat 19407871468909159, Int.negSucc 8162307949033455, Int.negSucc 8766577437823149, Int.ofNat 13001221825778673, Int.negSucc 2861661138877307, Int.negSucc 6946884080234611, Int.ofNat 5651295415492260, Int.ofNat 1523121263967482,
    Int.negSucc 3884370198327964, Int.ofNat 424767054237690, Int.ofNat 1947528194145804, Int.negSucc 578779495215164, Int.negSucc 892496903346398, Int.ofNat 332397334259030, Int.ofNat 429145845960550, Int.negSucc 125884516734040,
    Int.negSucc 222517957730383, Int.ofNat 12946309695381, Int.ofNat 113977847029847, Int.ofNat 29878684940509, Int.negSucc 50143745044551, Int.negSucc 33734876437274, Int.ofNat 15158918650565, Int.ofNat 23391054393157,
    Int.ofNat 297345228287, Int.negSucc 12675851593586, Int.negSucc 4883422137061, Int.ofNat 5983557384927, Int.ofNat 4903177027774, Int.negSucc 2776189560776, Int.negSucc 3858672510329, Int.ofNat 1674864759923,
    Int.ofNat 2864082308617, Int.negSucc 1570360659988, Int.negSucc 1884709616185, Int.ofNat 1580352733800, Int.ofNat 809038848978, Int.negSucc 1177184445804, Int.ofNat 190057687013, Int.ofNat 367272970257,
    Int.negSucc 515941897764, Int.ofNat 175803608615, Int.ofNat 153928855416, Int.negSucc 124689814951, Int.ofNat 83384966358, Int.negSucc 21029628180, Int.negSucc 17277641002, Int.ofNat 11280004169,
    Int.negSucc 11437253549, Int.ofNat 4027976033, Int.negSucc 2104735263, Int.ofNat 571182886, Int.negSucc 202540003, Int.ofNat 45439668, Int.negSucc 11676734, Int.ofNat 2246301,
    Int.negSucc 422305, Int.ofNat 71024, Int.negSucc 8895, Int.ofNat 1281, Int.negSucc 7, Int.negSucc 2, Int.ofNat 7, Int.negSucc 3
],
  [
    Int.negSucc 69386468180817048, Int.ofNat 128800497722794382, Int.negSucc 102348551127470763, Int.ofNat 68328113604658623, Int.negSucc 37183567196282011, Int.ofNat 15960232383432411, Int.negSucc 5502284951080007, Int.ofNat 1759324521209765,
    Int.ofNat 12012323190372, Int.negSucc 2139682498209378, Int.ofNat 4424820549723721, Int.negSucc 5209856360662061, Int.ofNat 2420521360940649, Int.ofNat 4127943129203829, Int.negSucc 10047070201657394, Int.ofNat 8932239700874601,
    Int.ofNat 45480899414012, Int.negSucc 8880669355200874, Int.ofNat 8689366120744970, Int.negSucc 234761303924019, Int.negSucc 6675495148373274, Int.ofNat 4963107588366183, Int.ofNat 1523122140387990, Int.negSucc 4158166323206281,
    Int.ofNat 1025720473733508, Int.ofNat 2095283673154607, Int.negSucc 1265164590476334, Int.negSucc 830346441132357, Int.ofNat 825058603201346, Int.ofNat 329596940689904, Int.negSucc 438794323528265, Int.negSucc 169029765384142,
    Int.ofNat 204624351731190, Int.ofNat 110317851614146, Int.negSucc 76356354011132, Int.negSucc 73168677259053, Int.ofNat 14436376027089, Int.ofNat 43019630009072, Int.ofNat 8346411204036, Int.negSucc 21236490108413,
    Int.negSucc 12397939623898, Int.ofNat 8351388823416, Int.ofNat 10204755887050, Int.negSucc 2209678313853, Int.negSucc 7141083991031, Int.negSucc 153275972653, Int.ofNat 4884382373201, Int.ofNat 639939641151,
    Int.negSucc 3428551022708, Int.negSucc 193000950841, Int.ofNat 2220793225203, Int.negSucc 534812392714, Int.negSucc 974120008980, Int.ofNat 980938883312, Int.negSucc 85662077399, Int.negSucc 677150653003,
    Int.ofNat 404120026896, Int.ofNat 24980425612, Int.negSucc 116774111309, Int.ofNat 148453474657, Int.negSucc 55388699503, Int.negSucc 5023066405, Int.ofNat 10716414728, Int.negSucc 16742127377,
    Int.ofNat 6563303122, Int.negSucc 3917605973, Int.ofNat 1129704680, Int.negSucc 436613351, Int.ofNat 102246861, Int.negSucc 28118589, Int.ofNat 5587179, Int.negSucc 1117136,
    Int.ofNat 193336, Int.negSucc 26553, Int.ofNat 3953, Int.negSucc 144, Int.ofNat 9, Int.ofNat 18, Int.negSucc 4, Int.negSucc 0
]
]

private def st_LL_bx0_p3 : List (List Int) := [
  [
    Int.ofNat 9227669467451346, Int.negSucc 17074157069144953, Int.ofNat 13522747256163412, Int.negSucc 9077451983922464, Int.ofNat 4894415643955045, Int.negSucc 1528278731482025, Int.negSucc 831041745382352, Int.ofNat 2082575402940005,
    Int.negSucc 2140589888882249, Int.ofNat 1143455539041427, Int.ofNat 551583279551355, Int.negSucc 2483897760541083, Int.ofNat 3943871011393243, Int.negSucc 3691541997108441, Int.ofNat 710826581804208, Int.ofNat 3816297818722975,
    Int.negSucc 6198735431971209, Int.ofNat 3532387695038738, Int.ofNat 2281811375951846, Int.negSucc 5598326138669311, Int.ofNat 3115436801696584, Int.ofNat 2032542520892846, Int.negSucc 3884369578256093, Int.ofNat 1025721317082769,
    Int.ofNat 2108431338105839, Int.negSucc 1682846434252120, Int.negSucc 640497297629473, Int.ofNat 1201780540216363, Int.ofNat 60303837983624, Int.negSucc 669968715672776, Int.ofNat 46867850743312, Int.ofNat 351490628813807,
    Int.negSucc 21737280639966, Int.negSucc 182888685776333, Int.negSucc 10145383212133, Int.ofNat 89542425701274, Int.ofNat 24087691132743, Int.negSucc 37520496324208, Int.negSucc 23732943521385, Int.ofNat 11157194392319,
    Int.ofNat 17310370059794, Int.ofNat 3709173091, Int.negSucc 10666860254781, Int.negSucc 3294445993296, Int.ofNat 5978114051309, Int.ofNat 3370155898634, Int.negSucc 3462065582323, Int.negSucc 2393163359355,
    Int.ofNat 2464966034799, Int.ofNat 1081370063580, Int.negSucc 2041943622071, Int.ofNat 139511202933, Int.ofNat 1479467547374, Int.negSucc 791628473175, Int.negSucc 516165382288, Int.ofNat 572091664937,
    Int.negSucc 227567179960, Int.negSucc 34381852152, Int.ofNat 202892691401, Int.negSucc 100760135483, Int.ofNat 24552278719, Int.ofNat 3895365398, Int.negSucc 21625124723, Int.ofNat 9763821667,
    Int.negSucc 6828437614, Int.ofNat 2105304231, Int.negSucc 891650847, Int.ofNat 218467342, Int.negSucc 64370028, Int.ofNat 13218852, Int.negSucc 2804561, Int.ofNat 498937,
    Int.negSucc 73912, Int.ofNat 11355, Int.negSucc 686, Int.ofNat 72, Int.ofNat 42, Int.negSucc 6, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.negSucc 1517394502470031, Int.ofNat 2884807753675677, Int.negSucc 2535849460937362, Int.ofNat 2143113663050227, Int.negSucc 1838287152642873, Int.ofNat 1605074056459736, Int.negSucc 1418695975791553, Int.ofNat 1261032128264068,
    Int.negSucc 1165262122103222, Int.ofNat 1067965492785533, Int.negSucc 828422036261953, Int.ofNat 249311264504049, Int.ofNat 777022193146807, Int.negSucc 2060916418840975, Int.ofNat 2867775606276760, Int.negSucc 2128406729674059,
    Int.negSucc 380062884920599, Int.ofNat 3091419661962621, Int.negSucc 3484909901904187, Int.ofNat 818556876476281, Int.ofNat 2481553603463804, Int.negSucc 3036855946599876, Int.ofNat 424767556540363, Int.ofNat 2095283478706337,
    Int.negSucc 1682846405166060, Int.negSucc 543727753722435, Int.ofNat 1397568127991241, Int.negSucc 207397182481367, Int.negSucc 779298014088982, Int.ofNat 318472760479243, Int.ofNat 378373191988093, Int.negSucc 222142178400214,
    Int.negSucc 196160181218215, Int.ofNat 118748077618973, Int.ofNat 115948016598261, Int.negSucc 49694535359546, Int.negSucc 70272281674786, Int.ofNat 12000832076500, Int.ofNat 39090237714699, Int.ofNat 4020940911723,
    Int.negSucc 19090037598509, Int.negSucc 8025531598003, Int.ofNat 8320095859489, Int.ofNat 7080542029810, Int.negSucc 3505844852213, Int.negSucc 5188038622262, Int.ofNat 1877431515182, Int.ofNat 3666508379114,
    Int.negSucc 1691283056949, Int.negSucc 2400466197511, Int.ofNat 1768700024544, Int.ofNat 1122321752373, Int.negSucc 1403876003198, Int.ofNat 77256265327, Int.ofNat 520435137910, Int.negSucc 551216798952,
    Int.ofNat 144203181123, Int.ofNat 206226412745, Int.negSucc 144241040114, Int.ofNat 75908418676, Int.negSucc 13526622101, Int.negSucc 23191223699, Int.ofNat 12988131037, Int.negSucc 11105343319,
    Int.ofNat 3691380513, Int.negSucc 1725562883, Int.ofNat 443576034, Int.negSucc 140267929, Int.ofNat 29802463, Int.negSucc 6702679, Int.ofNat 1225312, Int.negSucc 193834,
    Int.ofNat 30725, Int.negSucc 2456, Int.ofNat 290, Int.ofNat 89, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 73804974444439, Int.ofNat 259488584407421, Int.negSucc 553208192528986, Int.ofNat 905469171658644, Int.negSucc 1055521196561337, Int.ofNat 841375511117781, Int.negSucc 349125520537834, Int.negSucc 67730996091395,
    Int.ofNat 147614579626762, Int.ofNat 138924289299739, Int.negSucc 547755983120236, Int.ofNat 837222043873364, Int.negSucc 795242705445633, Int.ofNat 321010793025791, Int.ofNat 589420215316731, Int.negSucc 1596245584741079,
    Int.ofNat 1957366998573083, Int.negSucc 1033585394280540, Int.negSucc 875121364511027, Int.ofNat 2252282452771339, Int.negSucc 1703699461066908, Int.negSucc 416007764827100, Int.ofNat 1947528220929062, Int.negSucc 1265165307253431,
    Int.negSucc 640497622821740, Int.ofNat 1397568331874629, Int.negSucc 317120989674557, Int.negSucc 813836229780795, Int.ofNat 529837747907227, Int.ofNat 328023767136871, Int.negSucc 403646977567831, Int.negSucc 111842807465434,
    Int.ofNat 244583883232247, Int.ofNat 53556935367935, Int.negSucc 134000385608734, Int.negSucc 43472053632384, Int.ofNat 66931722421255, Int.ofNat 36373074256325, Int.negSucc 28982882693595, Int.negSucc 26137840133908,
    Int.ofNat 9781333859580, Int.ofNat 16717200833541, Int.negSucc 1675156270316, Int.negSucc 10169993426178, Int.negSucc 992666817061, Int.ofNat 6360866995573, Int.ofNat 1350186617794, Int.negSucc 4291417826811,
    Int.negSucc 694915886305, Int.ofNat 2846669197261, Int.negSucc 280550054210, Int.negSucc 1415674322607, Int.ofNat 977032662616, Int.ofNat 116066230250, Int.negSucc 807125695909, Int.ofNat 401076839049,
    Int.ofNat 110577644007, Int.negSucc 160892607222, Int.ofNat 146720911156, Int.negSucc 45372424314, Int.negSucc 16739312947, Int.ofNat 14762009912, Int.negSucc 16751703407, Int.ofNat 6074586352,
    Int.negSucc 3164448952, Int.ofNat 856155045, Int.negSucc 291170076, Int.ofNat 64081249, Int.negSucc 15268914, Int.ofNat 2866460, Int.negSucc 480591, Int.ofNat 78510,
    Int.negSucc 7521, Int.ofNat 946, Int.ofNat 169, Int.negSucc 27, Int.ofNat 13, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 112902701417290, Int.negSucc 188124038573390, Int.ofNat 89626116005334, Int.ofNat 26636349410950, Int.negSucc 48377751634664, Int.negSucc 95616326262577, Int.ofNat 350007694867264, Int.negSucc 542961228097643,
    Int.ofNat 531911102016298, Int.negSucc 313889148515879, Int.negSucc 24507496837898, Int.ofNat 368226822301230, Int.negSucc 659676617020428, Int.ofNat 808139053428945, Int.negSucc 714652190834707, Int.ofNat 245860924903969,
    Int.ofNat 534052274759716, Int.negSucc 1240562065670303, Int.ofNat 1261329989272285, Int.negSucc 315360002482610, Int.negSucc 987222897770123, Int.ofNat 1483768890209083, Int.negSucc 578780184447364, Int.negSucc 830346756382235,
    Int.ofNat 1201780507334370, Int.negSucc 207397164018666, Int.negSucc 813835981336746, Int.ofNat 608184114656146, Int.ofNat 281000311934338, Int.negSucc 518441162384785, Int.negSucc 2844324371415, Int.ofNat 321534131353825,
    Int.negSucc 61773002545772, Int.negSucc 179530081007488, Int.ofNat 41749425517947, Int.ofNat 99569223609665, Int.negSucc 12606366447163, Int.negSucc 55398596513601, Int.negSucc 3680390039849, Int.ofNat 29863743045922,
    Int.ofNat 8765742044751, Int.negSucc 15290617396432, Int.negSucc 8324358869616, Int.ofNat 7493206356782, Int.ofNat 6262390634277, Int.negSucc 3834387636502, Int.negSucc 4143424429926, Int.ofNat 2535173654999,
    Int.ofNat 2175180083046, Int.negSucc 2180597697916, Int.negSucc 447718152671, Int.ofNat 1763441703937, Int.negSucc 638005934474, Int.negSucc 797990748383, Int.ofNat 657662445376, Int.negSucc 117393701420,
    Int.negSucc 116711037534, Int.ofNat 222712891523, Int.negSucc 92456272169, Int.ofNat 3875161244, Int.ofNat 12531653408, Int.negSucc 23196548136, Int.ofNat 9345044681, Int.negSucc 5497911121,
    Int.ofNat 1571388878, Int.negSucc 576246093, Int.ofNat 131543601, Int.negSucc 33200284, Int.ofNat 6396291, Int.negSucc 1130144, Int.ofNat 189775, Int.negSucc 20602,
    Int.ofNat 2720, Int.ofNat 282, Int.negSucc 52, Int.ofNat 36, Int.negSucc 6, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 175924516581333, Int.negSucc 377912264167430, Int.ofNat 441291952859245, Int.negSucc 522096888440345, Int.ofNat 553555418648313, Int.negSucc 498289113018018, Int.ofNat 367434231012793, Int.negSucc 240476067188492,
    Int.ofNat 174732570078592, Int.negSucc 167783295029378, Int.ofNat 162758088133449, Int.negSucc 95892475697364, Int.negSucc 52371498157816, Int.ofNat 276885021950784, Int.negSucc 509066092605402, Int.ofNat 653302419735178,
    Int.negSucc 551096659402148, Int.ofNat 121505546911326, Int.ofNat 512706063935947, Int.negSucc 943033303257453, Int.ofNat 725093738600230, Int.ofNat 109133212626306, Int.negSucc 892497241085650, Int.ofNat 825058797892050,
    Int.ofNat 60304111803971, Int.negSucc 779298108323299, Int.ofNat 529837701935907, Int.ofNat 281000561247979, Int.negSucc 556555006829855, Int.ofNat 63754237770245, Int.ofNat 352332418520496, Int.negSucc 163167530074483,
    Int.negSucc 178189607447175, Int.ofNat 138256969528779, Int.ofNat 87637462214893, Int.negSucc 85403610413994, Int.negSucc 49294184379265, Int.ofNat 42886608913894, Int.ofNat 31598264255163, Int.negSucc 17521284511323,
    Int.negSucc 20697864133654, Int.ofNat 5462744010920, Int.ofNat 12971590654763, Int.negSucc 1010871321883, Int.negSucc 7943692450885, Int.ofNat 117377325034, Int.ofNat 5088843397253, Int.negSucc 661580529286,
    Int.negSucc 3347538002831, Int.ofNat 1401398203258, Int.ofNat 1849231694386, Int.negSucc 1516414538065, Int.negSucc 352942246754, Int.ofNat 776123502187, Int.negSucc 466826850602, Int.ofNat 20929874143,
    Int.ofNat 274557380279, Int.negSucc 149403384649, Int.ofNat 44848231765, Int.ofNat 2672785679, Int.negSucc 28921525296, Int.ofNat 13351552194, Int.negSucc 9044265416, Int.ofNat 2743044672,
    Int.negSucc 1088130928, Int.ofNat 258064891, Int.negSucc 69011310, Int.ofNat 13645581, Int.negSucc 2533319, Int.ofNat 436949, Int.negSucc 52280, Int.ofNat 7257,
    Int.ofNat 346, Int.negSucc 89, Int.ofNat 82, Int.negSucc 11, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 48939430234253, Int.negSucc 130544863679673, Int.ofNat 238845098504817, Int.negSucc 356123226531659, Int.ofNat 402360551580654, Int.negSucc 286270760451252, Int.ofNat 68499006157537, Int.ofNat 126635629029528,
    Int.negSucc 167963038593112, Int.ofNat 69083829354587, Int.ofNat 89545053365540, Int.negSucc 208695813045576, Int.ofNat 243807900315768, Int.negSucc 190212615190648, Int.ofNat 42080641068559, Int.ofNat 166715404467870,
    Int.negSucc 396535693819011, Int.ofNat 511585203167265, Int.negSucc 394613614571995, Int.negSucc 2355321302063, Int.ofNat 485808110056298, Int.negSucc 673034117182724, Int.ofNat 332397706896461, Int.ofNat 329597371544984,
    Int.negSucc 669968585842785, Int.ofNat 318472804507513, Int.ofNat 328023507756130, Int.negSucc 518441262364510, Int.ofNat 63754506929779, Int.ofNat 359103415024401, Int.negSucc 214638361431585, Int.negSucc 157646286186132,
    Int.ofNat 201973679373674, Int.ofNat 46019896890714, Int.negSucc 142441768120087, Int.negSucc 9976020955838, Int.ofNat 87174969350448, Int.ofNat 5817295904191, Int.negSucc 48191487361266, Int.negSucc 7682193168453,
    Int.ofNat 24854566330605, Int.ofNat 7703155481275, Int.negSucc 12640103074410, Int.negSucc 6126046210316, Int.ofNat 6980367198721, Int.ofNat 4274744212399, Int.negSucc 4617572906231, Int.negSucc 2490754378725,
    Int.ofNat 3378584527888, Int.ofNat 788983986300, Int.negSucc 2081693324663, Int.ofNat 554405734801, Int.ofNat 596437503856, Int.negSucc 858156636114, Int.ofNat 266080793004, Int.ofNat 260038457083,
    Int.negSucc 201877906271, Int.ofNat 109873337812, Int.negSucc 19040070004, Int.negSucc 31134317822, Int.ofNat 17515097170, Int.negSucc 14072527461, Int.ofNat 4554069754, Int.negSucc 1961833080,
    Int.ofNat 484207442, Int.negSucc 137244508, Int.ofNat 27854883, Int.negSucc 5421269, Int.ofNat 958862, Int.negSucc 123935, Int.ofNat 18110, Int.ofNat 84,
    Int.negSucc 119, Int.ofNat 176, Int.negSucc 22, Int.ofNat 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 81982321592549, Int.ofNat 158225698501573, Int.negSucc 151112005299111, Int.ofNat 133681702672730, Int.negSucc 125522392250043, Int.ofNat 119602527327036, Int.negSucc 127090989740121, Int.ofNat 116509152788700,
    Int.negSucc 94727822930629, Int.ofNat 38328468262787, Int.ofNat 22967172948981, Int.negSucc 102483586817099, Int.ofNat 168405547017387, Int.negSucc 226186796917347, Int.ofNat 241546761849404, Int.negSucc 196300903730186,
    Int.ofNat 74081035769507, Int.ofNat 124789362914886, Int.negSucc 315306287568517, Int.ofNat 400771024533644, Int.negSucc 247385414753419, Int.negSucc 102720844671397, Int.ofNat 429146089008877, Int.negSucc 438794223116751,
    Int.ofNat 46867806948182, Int.ofNat 378373188785697, Int.negSucc 403647015037193, Int.negSucc 2844498611542, Int.ofNat 352332425617516, Int.negSucc 214638144685922, Int.negSucc 147193112897899, Int.ofNat 226565981710597,
    Int.ofNat 6383170679311, Int.negSucc 164410959955301, Int.ofNat 39876154936016, Int.ofNat 104850165962464, Int.negSucc 36571779224367, Int.negSucc 63211388403926, Int.ofNat 21296027591749, Int.ofNat 36795000552982,
    Int.negSucc 9543491040814, Int.negSucc 21057873481279, Int.ofNat 3422858259257, Int.ofNat 12221538844347, Int.negSucc 1088626564384, Int.negSucc 7356850986611, Int.ofNat 823637672408, Int.ofNat 4272218859254,
    Int.negSucc 1366029153721, Int.negSucc 1830194855582, Int.ofNat 1713176060973, Int.ofNat 6444210839, Int.negSucc 1140717227325, Int.ofNat 595362214164, Int.ofNat 133685215805, Int.negSucc 225811896491,
    Int.ofNat 196793333785, Int.negSucc 56380699000, Int.negSucc 25655570491, Int.ofNat 20640602395, Int.negSucc 20675022648, Int.ofNat 7189763967, Int.negSucc 3379582265, Int.ofNat 869608421,
    Int.negSucc 261359247, Int.ofNat 54459837, Int.negSucc 11089197, Int.ofNat 2004683, Int.negSucc 274676, Int.ofNat 41840, Int.negSucc 1021, Int.negSucc 143,
    Int.ofNat 368, Int.negSucc 45, Int.ofNat 13, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 73771959662800, Int.ofNat 167599887155753, Int.negSucc 235548455092593, Int.ofNat 308581351255121, Int.negSucc 335259739763752, Int.ofNat 256759027088528, Int.negSucc 106468946197083, Int.negSucc 35010872047361,
    Int.ofNat 91594128895592, Int.negSucc 63307862295776, Int.ofNat 8819251240262, Int.ofNat 26003923035671, Int.negSucc 9047225531196, Int.negSucc 35768626354562, Int.ofNat 108736009926445, Int.negSucc 168517032222927,
    Int.ofNat 205520324928355, Int.negSucc 175573665678577, Int.ofNat 65355147940493, Int.ofNat 104888004375942, Int.negSucc 269428272841543, Int.ofNat 293442580605206, Int.negSucc 125884702511797, Int.negSucc 169030073363528,
    Int.ofNat 351490529010108, Int.negSucc 222142237690013, Int.negSucc 111842619750527, Int.ofNat 321534242982106, Int.negSucc 163167721593858, Int.negSucc 157646321372743, Int.ofNat 226566133858403, Int.negSucc 9024407102744,
    Int.negSucc 164567440218973, Int.ofNat 76468160252941, Int.ofNat 95141702122371, Int.negSucc 75502830298770, Int.negSucc 52876377339745, Int.ofNat 52737128160514, Int.ofNat 30760940356566, Int.negSucc 31404890963335,
    Int.negSucc 18535091093362, Int.ofNat 17190724469561, Int.ofNat 11130904387161, Int.negSucc 9273593208651, Int.negSucc 6368533661772, Int.ofNat 5549587662590, Int.ofNat 2966602328672, Int.negSucc 3888414890722,
    Int.negSucc 435423622254, Int.ofNat 2674212369438, Int.negSucc 979710201347, Int.negSucc 1124355492397, Int.ofNat 936198185568, Int.negSucc 136796525813, Int.negSucc 190127306270, Int.ofNat 294461016900,
    Int.negSucc 111111011552, Int.negSucc 7205100595, Int.ofNat 20798471497, Int.negSucc 28601755570, Int.ofNat 10789649897, Int.negSucc 5566589296, Int.ofNat 1495955938, Int.negSucc 476980716,
    Int.ofNat 102110525, Int.negSucc 21733265, Int.ofNat 4008519, Int.negSucc 576697, Int.ofNat 91701, Int.negSucc 4428, Int.negSucc 78, Int.ofNat 736,
    Int.negSucc 97, Int.ofNat 35, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
]
]

private def st_LL_bx0_p4 : List (List Int) := [
  [
    Int.ofNat 12455744158125, Int.negSucc 14709021229514, Int.negSucc 3462782934380, Int.ofNat 33344466863140, Int.negSucc 45604496431663, Int.ofNat 37538367253216, Int.negSucc 4621117347037, Int.negSucc 17040024596356,
    Int.ofNat 16706079664873, Int.ofNat 14381351978404, Int.negSucc 51910353445321, Int.ofNat 83168645254896, Int.negSucc 96534593721421, Int.ofNat 87557272082040, Int.negSucc 59588229546229, Int.ofNat 4791161320356,
    Int.ofNat 60335964413446, Int.negSucc 130811327459099, Int.ofNat 167706322391584, Int.negSucc 145455882131655, Int.ofNat 44874378068750, Int.ofNat 109178158501925, Int.negSucc 222518059880327, Int.ofNat 204624211863476,
    Int.negSucc 21737352489987, Int.negSucc 196160146035781, Int.ofNat 244583954622353, Int.negSucc 61772912405064, Int.negSucc 178189610748706, Int.ofNat 201973538867079, Int.ofNat 6383156371406, Int.negSucc 164567336178772,
    Int.ofNat 89204012042678, Int.ofNat 79558089242042, Int.negSucc 98685629254399, Int.negSucc 26251494793460, Int.ofNat 73857091817248, Int.ofNat 6863097368312, Int.negSucc 47346160427355, Int.negSucc 2389019282529,
    Int.ofNat 28118118445255, Int.ofNat 1372513905194, Int.negSucc 16110331408267, Int.negSucc 394336459344, Int.ofNat 9354978745244, Int.negSucc 925978601868, Int.negSucc 5536755180306, Int.ofNat 2028328916357,
    Int.ofNat 2872333931698, Int.negSucc 2174539150312, Int.negSucc 641935692936, Int.ofNat 1171015751145, Int.negSucc 551980352854, Int.negSucc 63431728617, Int.ofNat 381259046134, Int.negSucc 181275597694,
    Int.ofNat 29799639991, Int.ofNat 15359604027, Int.negSucc 37091776134, Int.ofNat 15381745110, Int.negSucc 8773503363, Int.ofNat 2466720554, Int.negSucc 834769953, Int.ofNat 183748112,
    Int.negSucc 40851402, Int.ofNat 7674797, Int.negSucc 1152985, Int.ofNat 192702, Int.negSucc 13808, Int.ofNat 569, Int.ofNat 1292, Int.negSucc 163,
    Int.ofNat 72, Int.negSucc 9, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 40818915021263, Int.negSucc 98778390881430, Int.ofNat 135919194989091, Int.negSucc 185086976092476, Int.ofNat 193698077393150, Int.negSucc 142119883708224, Int.ofNat 33667581191928, Int.ofNat 62508340878296,
    Int.negSucc 111697122146302, Int.ofNat 100500221299930, Int.negSucc 73762219524535, Int.ofNat 53895854180732, Int.negSucc 57030097339822, Int.ofNat 71593195983700, Int.negSucc 83676743235829, Int.ofNat 87741954827000,
    Int.negSucc 65706498361834, Int.ofNat 26537689780085, Int.ofNat 39319619122413, Int.negSucc 101988150367049, Int.ofNat 137985413554797, Int.negSucc 114012926037301, Int.ofNat 12946438882072, Int.ofNat 110318030210674,
    Int.negSucc 182888650118283, Int.ofNat 118748100460646, Int.ofNat 53556824937434, Int.negSucc 179530144017689, Int.ofNat 138257079780455, Int.ofNat 46019917341820, Int.negSucc 164411032374683, Int.ofNat 76468160419544,
    Int.ofNat 79558130339314, Int.negSucc 105727844101128, Int.negSucc 4443858042075, Int.ofNat 82250484973169, Int.negSucc 23441161475655, Int.negSucc 52087284014853, Int.ofNat 22969682015381, Int.ofNat 30514506361224,
    Int.negSucc 15525868054726, Int.negSucc 17329037631809, Int.ofNat 9784736061652, Int.ofNat 9677334941959, Int.negSucc 6755184534864, Int.negSucc 5040090465647, Int.ofNat 5021773802282, Int.ofNat 1836923132254,
    Int.negSucc 3237336171216, Int.ofNat 379178553744, Int.ofNat 1161445244106, Int.negSucc 1067912532808, Int.ofNat 176537940888, Int.ofNat 426668568602, Int.negSucc 259960484055, Int.ofNat 89975584461,
    Int.ofNat 1251804591, Int.negSucc 44758114220, Int.ofNat 20810736174, Int.negSucc 13242759069, Int.ofNat 3901662058, Int.negSucc 1401996665, Int.ofNat 317627404, Int.negSucc 73707825,
    Int.ofNat 14070363, Int.negSucc 2190721, Int.ofNat 383129, Int.negSucc 34310, Int.ofNat 2201, Int.ofNat 2170, Int.negSucc 262, Int.ofNat 136,
    Int.negSucc 14, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 13042625507094, Int.negSucc 29264771331598, Int.ofNat 39531666328974, Int.negSucc 50846036592466, Int.ofNat 57578893985277, Int.negSucc 48604988726935, Int.ofNat 33857708381702, Int.negSucc 15789981173983,
    Int.ofNat 15501359165574, Int.negSucc 17177225746200, Int.ofNat 30162406055867, Int.negSucc 26459370036267, Int.ofNat 24036023503453, Int.negSucc 2691481398687, Int.negSucc 16537082397613, Int.ofNat 43573983322223,
    Int.negSucc 65844250481786, Int.ofNat 73066842537797, Int.negSucc 67920978572329, Int.ofNat 25911720876966, Int.ofNat 25032710187483, Int.negSucc 87312588758856, Int.ofNat 113977869849562, Int.negSucc 76356276634132,
    Int.negSucc 10145320327869, Int.ofNat 115947995956770, Int.negSucc 134000433178080, Int.ofNat 41749387215310, Int.ofNat 87637460039219, Int.negSucc 142441695156595, Int.ofNat 39876169806407, Int.ofNat 95141643699342,
    Int.negSucc 98685633051216, Int.negSucc 4443837624577, Int.ofNat 83763955215007, Int.negSucc 44163257813737, Int.negSucc 49285884793055, Int.ofNat 48256553591402, Int.ofNat 24386983910030, Int.negSucc 34962173288673,
    Int.negSucc 11352808698811, Int.ofNat 21744460222912, Int.ofNat 5108961458526, Int.negSucc 13087762002836, Int.negSucc 1683089505375, Int.ofNat 7710456666801, Int.negSucc 603246271228, Int.negSucc 3770620300592,
    Int.ofNat 1870135196347, Int.ofNat 787905300417, Int.negSucc 1597016277388, Int.ofNat 533722963043, Int.ofNat 396504089009, Int.negSucc 335213965484, Int.ofNat 175502123575, Int.negSucc 24548059329,
    Int.negSucc 49597037513, Int.ofNat 26683128924, Int.negSucc 19160565485, Int.ofNat 5924116361, Int.negSucc 2261101665, Int.ofNat 527834135, Int.negSucc 127784670, Int.ofNat 24741812,
    Int.negSucc 3973025, Int.ofNat 724068, Int.negSucc 73922, Int.ofNat 4818, Int.ofNat 3927, Int.negSucc 588, Int.ofNat 316, Int.negSucc 38,
    Int.ofNat 5, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 8418471449973, Int.ofNat 32459152063878, Int.negSucc 52641004179256, Int.ofNat 88647220852541, Int.negSucc 88885567679756, Int.ofNat 55938717423471, Int.ofNat 21009266632791, Int.negSucc 82571685917961,
    Int.ofNat 114669895786703, Int.negSucc 102219512924309, Int.ofNat 77383716792931, Int.negSucc 57178514291682, Int.ofNat 44191653823407, Int.negSucc 43564772353450, Int.ofNat 30401879063072, Int.negSucc 24232180399571,
    Int.negSucc 3025859315875, Int.ofNat 22382711009458, Int.negSucc 49750730339259, Int.ofNat 64350978594325, Int.negSucc 54495392583202, Int.ofNat 29993510711573, Int.ofNat 29878586330025, Int.negSucc 73168776238355,
    Int.ofNat 89542430522794, Int.negSucc 49694528834516, Int.negSucc 43471999411295, Int.ofNat 99569249620397, Int.negSucc 85403668171829, Int.negSucc 9976028748195, Int.ofNat 104850193039390, Int.negSucc 75502833012016,
    Int.negSucc 26251499716225, Int.ofNat 82250486930243, Int.negSucc 44163260015633, Int.negSucc 46997906005178, Int.ofNat 63844216242883, Int.ofNat 15612096182040, Int.negSucc 51489184123449, Int.negSucc 643257500299,
    Int.ofNat 32674774788446, Int.negSucc 3677813687596, Int.negSucc 18412779518569, Int.ofNat 4306874994232, Int.ofNat 9316167177997, Int.negSucc 4224207870440, Int.negSucc 3464239832708, Int.ofNat 3626177034703,
    Int.negSucc 8380554624, Int.negSucc 2026599466119, Int.ofNat 988601288110, Int.ofNat 261100642934, Int.negSucc 391613083345, Int.ofNat 284893990664, Int.negSucc 64356152951, Int.negSucc 49176739786,
    Int.ofNat 32356597136, Int.negSucc 26603045406, Int.ofNat 8641594152, Int.negSucc 3504026493, Int.ofNat 843755151, Int.negSucc 212950026, Int.ofNat 41756596, Int.negSucc 6898816,
    Int.ofNat 1312982, Int.negSucc 149664, Int.ofNat 10602, Int.ofNat 6568, Int.negSucc 1208, Int.ofNat 690, Int.negSucc 105, Int.ofNat 23,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 13766473544529, Int.ofNat 23769216631763, Int.negSucc 21416646660069, Int.ofNat 13189692535015, Int.negSucc 14075636213002, Int.ofNat 14922642404371, Int.negSucc 28448440649941, Int.ofNat 30454305929471,
    Int.negSucc 36012773803322, Int.ofNat 21624048927813, Int.negSucc 16594995293169, Int.negSucc 2420559656944, Int.ofNat 7477112391359, Int.negSucc 22556638757704, Int.ofNat 28061783990422, Int.negSucc 33874090775878,
    Int.ofNat 36088057317731, Int.negSucc 23133909904848, Int.ofNat 13681680179969, Int.ofNat 17170996649335, Int.negSucc 35092336961619, Int.ofNat 53311317227780, Int.negSucc 50143726404346, Int.ofNat 14436366598985,
    Int.ofNat 24087668083690, Int.negSucc 70272286473590, Int.ofNat 66931735993015, Int.negSucc 12606352538767, Int.negSucc 49294179638454, Int.ofNat 87174944014275, Int.negSucc 36571786079544, Int.negSucc 52876355615319,
    Int.ofNat 73857091020025, Int.negSucc 23441167368276, Int.negSucc 49285882703982, Int.ofNat 63844213069770, Int.ofNat 11584960432497, Int.negSucc 60842601769463, Int.ofNat 9414945463623, Int.ofNat 40569580024232,
    Int.negSucc 14008046259301, Int.negSucc 21866864501101, Int.ofNat 11762870122943, Int.ofNat 9482310273300, Int.negSucc 8469179254826, Int.negSucc 2229859909680, Int.ofNat 5369873386751, Int.negSucc 1197107895068,
    Int.negSucc 2251681442834, Int.ofNat 1500035029227, Int.ofNat 4374093662, Int.negSucc 413482895146, Int.ofNat 412518632488, Int.negSucc 119100896140, Int.negSucc 41025070782, Int.ofNat 36996359355,
    Int.negSucc 35488523472, Int.ofNat 12121342621, Int.negSucc 5221515860, Int.ofNat 1298261367, Int.negSucc 341287988, Int.ofNat 67664406, Int.negSucc 11467695, Int.ofNat 2277286,
    Int.negSucc 284655, Int.ofNat 23593, Int.ofNat 9004, Int.negSucc 1630, Int.ofNat 1117, Int.negSucc 141, Int.ofNat 29, Int.negSucc 8,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.negSucc 4096709941688, Int.negSucc 1832716170808, Int.ofNat 8809751334317, Int.negSucc 28187644151101, Int.ofNat 25535326185338, Int.negSucc 11689724893820, Int.negSucc 26659503167489, Int.ofNat 53410319998259,
    Int.negSucc 67718250257845, Int.ofNat 58401421423483, Int.negSucc 42546544847080, Int.ofNat 29326225955086, Int.negSucc 16088462796598, Int.ofNat 12620424270640, Int.ofNat 1615376097887, Int.negSucc 5040476517009,
    Int.ofNat 21148454374098, Int.negSucc 25064465677902, Int.ofNat 30859512148469, Int.negSucc 28063350335526, Int.ofNat 10556737252821, Int.ofNat 4191006788868, Int.negSucc 33734825496463, Int.ofNat 43019674213621,
    Int.negSucc 37520512682615, Int.ofNat 12000824965401, Int.ofNat 36373055842360, Int.negSucc 55398608755381, Int.ofNat 42886636213342, Int.ofNat 5817298406436, Int.negSucc 63211398943381, Int.ofNat 52737132132062,
    Int.ofNat 6863094313078, Int.negSucc 52087286979485, Int.ofNat 48256558774250, Int.ofNat 15612097253745, Int.negSucc 60842604580797, Int.ofNat 13500731204152, Int.ofNat 44585518318992, Int.negSucc 22264479267439,
    Int.negSucc 23518026886353, Int.ofNat 18950306437911, Int.ofNat 8457941962342, Int.negSucc 12631583838684, Int.negSucc 266517229837, Int.ofNat 6847033589312, Int.negSucc 2655999514691, Int.negSucc 2211609265497,
    Int.ofNat 2014476967958, Int.negSucc 369089529057, Int.negSucc 389131843364, Int.ofNat 549202878045, Int.negSucc 187810048735, Int.negSucc 23173608028, Int.ofNat 39708681615, Int.negSucc 45552702543,
    Int.ofNat 16365449667, Int.negSucc 7487065095, Int.ofNat 1923872558, Int.negSucc 526288098, Int.ofNat 105394056, Int.negSucc 18287355, Int.ofNat 3778597, Int.negSucc 504216,
    Int.ofNat 45446, Int.ofNat 11430, Int.negSucc 1808, Int.ofNat 1540, Int.negSucc 51, Int.negSucc 21, Int.ofNat 12, Int.negSucc 7,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 6753266818639, Int.negSucc 8217922097312, Int.negSucc 71164578966, Int.ofNat 14040724635201, Int.negSucc 15996642344879, Int.ofNat 8447716295204, Int.ofNat 15403067936553, Int.negSucc 28904915969831,
    Int.ofNat 36288199951949, Int.negSucc 21103968911808, Int.ofNat 10131303924595, Int.ofNat 7767017304025, Int.negSucc 11462732895327, Int.ofNat 18203971717129, Int.negSucc 16597835812600, Int.ofNat 14022346609232,
    Int.negSucc 10199657491628, Int.negSucc 1997203246067, Int.ofNat 7518437561490, Int.negSucc 22365550131149, Int.ofNat 24578074196697, Int.negSucc 24726490274893, Int.ofNat 15158889032638, Int.ofNat 8346391100789,
    Int.negSucc 23732942473255, Int.ofNat 39090251709944, Int.negSucc 28982879405460, Int.negSucc 3680392707513, Int.ofNat 31598259540352, Int.negSucc 48191485899777, Int.ofNat 21296029648445, Int.ofNat 30760937856884,
    Int.negSucc 47346158076315, Int.ofNat 22969681480014, Int.ofNat 24386982017950, Int.negSucc 51489182281521, Int.ofNat 9414945393608, Int.ofNat 44585517859495, Int.negSucc 25409076990436, Int.negSucc 24041474751915,
    Int.ofNat 24115631993371, Int.ofNat 6989497849607, Int.negSucc 16059272105926, Int.ofNat 1975216953746, Int.ofNat 7910567515369, Int.negSucc 4194544864368, Int.negSucc 1916426355262, Int.ofNat 2479649828470,
    Int.negSucc 831405833840, Int.negSucc 314934629331, Int.ofNat 683910488034, Int.negSucc 267426096547, Int.ofNat 5250776854, Int.ofNat 39733058031, Int.negSucc 56358962082, Int.ofNat 21292682177,
    Int.negSucc 10337944268, Int.ofNat 2746970926, Int.negSucc 781048250, Int.ofNat 157887957, Int.negSucc 28029423, Int.ofNat 6022979, Int.negSucc 846705, Int.ofNat 79785,
    Int.ofNat 14774, Int.negSucc 2789, Int.ofNat 2584, Int.negSucc 20, Int.negSucc 75, Int.ofNat 43, Int.negSucc 19, Int.ofNat 4,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 2871735996805, Int.negSucc 2570097969722, Int.ofNat 5896885236600, Int.negSucc 3056606653157, Int.ofNat 6544417627198, Int.negSucc 4490145215253, Int.ofNat 7965262929787, Int.negSucc 6633740810804,
    Int.ofNat 8492289862482, Int.negSucc 6840521966552, Int.ofNat 5230694663153, Int.negSucc 3229492825592, Int.negSucc 2025897880397, Int.ofNat 3605205026640, Int.negSucc 11060386777418, Int.ofNat 11368832765995,
    Int.negSucc 16912817061979, Int.ofNat 14539342676599, Int.negSucc 12141140961324, Int.ofNat 6055916267105, Int.ofNat 6071258639892, Int.negSucc 12853034165825, Int.ofNat 23391050897004, Int.negSucc 21236497150899,
    Int.ofNat 11157205040220, Int.ofNat 4020938254226, Int.negSucc 26137839962397, Int.ofNat 29863750071503, Int.negSucc 17521293798738, Int.negSucc 7682192255590, Int.ofNat 36795004821117, Int.negSucc 31404895335003,
    Int.negSucc 2389017374280, Int.ofNat 30514508643941, Int.negSucc 34962175717647, Int.negSucc 643258017611, Int.ofNat 40569580899027, Int.negSucc 22264479258153, Int.negSucc 24041474605285, Int.ofNat 25990364260720,
    Int.ofNat 5961396727814, Int.negSucc 18284970049664, Int.ofNat 3921212065507, Int.ofNat 8551065023355, Int.negSucc 5594948214947, Int.negSucc 1451316837083, Int.ofNat 2857465872733, Int.negSucc 1334358551524,
    Int.negSucc 197902526283, Int.ofNat 806053675386, Int.negSucc 353025264900, Int.ofNat 43534894346, Int.ofNat 36652337757, Int.negSucc 67346631168, Int.ofNat 26732169980, Int.negSucc 13756385452,
    Int.ofNat 3780843388, Int.negSucc 1115777955, Int.ofNat 227569403, Int.negSucc 41298630, Int.ofNat 9220584, Int.negSucc 1357596, Int.ofNat 136124, Int.ofNat 16586,
    Int.negSucc 4596, Int.ofNat 4801, Int.negSucc 359, Int.ofNat 35, Int.ofNat 11, Int.negSucc 8, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LL_bx0_p5 : List (List Int) := [
  [
    Int.ofNat 1217032902182, Int.negSucc 4687772777327, Int.ofNat 8298402498360, Int.negSucc 14305129021774, Int.ofNat 15144378061502, Int.negSucc 11888523456543, Int.ofNat 1459573119716, Int.ofNat 4560592667702,
    Int.negSucc 8313576593644, Int.ofNat 2377021896977, Int.ofNat 1247915894291, Int.negSucc 7710818879943, Int.ofNat 7425125044938, Int.negSucc 8133014647360, Int.ofNat 4908851863326, Int.negSucc 1184246628384,
    Int.negSucc 2470798109617, Int.ofNat 8949937691164, Int.negSucc 10862369874049, Int.ofNat 15017614896551, Int.negSucc 12294474405075, Int.ofNat 7438859513528, Int.ofNat 297357084782, Int.negSucc 12397927143970,
    Int.ofNat 17310375443049, Int.negSucc 19090044923368, Int.ofNat 9781330162743, Int.ofNat 8765741324775, Int.negSucc 20697862938317, Int.ofNat 24854569812322, Int.negSucc 9543491093952, Int.negSucc 18535093075665,
    Int.ofNat 28118117178983, Int.negSucc 15525866582995, Int.negSucc 11352808218730, Int.ofNat 32674773990838, Int.negSucc 14008045633371, Int.negSucc 23518027203052, Int.ofNat 24115631677080, Int.ofNat 5961397069275,
    Int.negSucc 19052819254429, Int.ofNat 5048833933689, Int.ofNat 8859903301062, Int.negSucc 6655718816621, Int.negSucc 955179914464, Int.ofNat 3130880512955, Int.negSucc 1817266206550, Int.negSucc 55655773052,
    Int.ofNat 907679211483, Int.negSucc 438399727505, Int.ofNat 89145760842, Int.ofNat 30562712461, Int.negSucc 77910323274, Int.ofNat 32433259958, Int.negSucc 17654904751, Int.ofNat 5018144533,
    Int.negSucc 1534681779, Int.ofNat 315771550, Int.negSucc 58534705, Int.ofNat 13547188, Int.negSucc 2069978, Int.ofNat 220649, Int.ofNat 13578, Int.negSucc 5892,
    Int.ofNat 7782, Int.negSucc 901, Int.ofNat 312, Int.negSucc 122, Int.ofNat 47, Int.negSucc 19, Int.ofNat 6, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 1266380001766, Int.ofNat 2352470437750, Int.negSucc 6393466428705, Int.ofNat 8453835101374, Int.negSucc 10275519123975, Int.ofNat 5257442935182, Int.ofNat 1119725886392, Int.negSucc 8503087046074,
    Int.ofNat 10596516742364, Int.negSucc 9903085036765, Int.ofNat 7685702908955, Int.negSucc 6184902681825, Int.ofNat 7165696853396, Int.negSucc 7293939785916, Int.ofNat 9458547165846, Int.negSucc 8405244632898,
    Int.ofNat 8428758986812, Int.negSucc 5205154737434, Int.ofNat 1342961730046, Int.ofNat 3041065293414, Int.negSucc 9086328490236, Int.ofNat 11131312936067, Int.negSucc 12675862563778, Int.ofNat 8351386044492,
    Int.ofNat 3705899274, Int.negSucc 8025527067114, Int.ofNat 16717204412361, Int.negSucc 15290621618328, Int.ofNat 5462746087567, Int.ofNat 7703154400234, Int.negSucc 21057875092318, Int.ofNat 17190727160899,
    Int.ofNat 1372513155158, Int.negSucc 17329038326472, Int.ofNat 21744460898366, Int.negSucc 3677814017361, Int.negSucc 21866864507676, Int.ofNat 18950306595930, Int.ofNat 6989497790807, Int.negSucc 18284970059822,
    Int.ofNat 5048833923678, Int.ofNat 8946954594251, Int.negSucc 7225981156202, Int.negSucc 579245142045, Int.ofNat 3301960274350, Int.negSucc 2217615617983, Int.ofNat 86564790720, Int.ofNat 984743832637,
    Int.negSucc 516855862156, Int.ofNat 137863174617, Int.ofNat 22144714544, Int.negSucc 87489540523, Int.ofNat 38091212402, Int.negSucc 21870802218, Int.ofNat 6424666192, Int.negSucc 2032609255,
    Int.ofNat 422025321, Int.negSucc 79884554, Int.ofNat 19126984, Int.negSucc 3008778, Int.ofNat 335096, Int.ofNat 5606, Int.negSucc 6896, Int.ofNat 11355,
    Int.negSucc 1243, Int.ofNat 522, Int.negSucc 253, Int.ofNat 119, Int.negSucc 54, Int.ofNat 18, Int.negSucc 8, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 4032863330569, Int.ofNat 8059503894710, Int.negSucc 7029078761916, Int.ofNat 6477811799727, Int.negSucc 5896813361176, Int.ofNat 7233856171362, Int.negSucc 8413792880311, Int.ofNat 10201757161911,
    Int.negSucc 9603426206930, Int.ofNat 9007222311681, Int.negSucc 6589037643226, Int.ofNat 5271353956637, Int.negSucc 2930579145672, Int.ofNat 1136409024216, Int.ofNat 1209636758735, Int.negSucc 3932735318932,
    Int.ofNat 5724621558752, Int.negSucc 8139747234018, Int.ofNat 7920444166832, Int.negSucc 7487698310093, Int.ofNat 4290621907209, Int.ofNat 430776525359, Int.negSucc 4883419344568, Int.ofNat 10204755312376,
    Int.negSucc 10666865432843, Int.ofNat 8320096663210, Int.negSucc 1675155732498, Int.negSucc 8324358323891, Int.ofNat 12971592188991, Int.negSucc 12640105109293, Int.ofNat 3422857673798, Int.ofNat 11130905792021,
    Int.negSucc 16110331180490, Int.ofNat 9784735088618, Int.ofNat 5108961658225, Int.negSucc 18412778996632, Int.ofNat 11762869589920, Int.ofNat 8457942109552, Int.negSucc 16059271941120, Int.ofNat 3921211886586,
    Int.ofNat 8859903364462, Int.negSucc 7225981169736, Int.negSucc 439482063034, Int.ofNat 3382550980465, Int.negSucc 2481843353242, Int.ofNat 201297901975, Int.ofNat 1037010707902, Int.negSucc 582043955601,
    Int.ofNat 184301979552, Int.ofNat 12600720501, Int.negSucc 95643461960, Int.ofNat 43382470657, Int.negSucc 26172479976, Int.ofNat 7936483214, Int.negSucc 2592561727, Int.ofNat 543452477,
    Int.negSucc 105017487, Int.ofNat 25971022, Int.negSucc 4188932, Int.ofNat 484731, Int.negSucc 8510, Int.negSucc 8900, Int.ofNat 16445, Int.negSucc 1542,
    Int.ofNat 597, Int.negSucc 285, Int.ofNat 145, Int.negSucc 71, Int.ofNat 28, Int.negSucc 12, Int.ofNat 2, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 1142668652670, Int.negSucc 2184314534655, Int.ofNat 2414221543714, Int.negSucc 2295950074405, Int.ofNat 1991272027893, Int.negSucc 887715671009, Int.negSucc 638830257573, Int.ofNat 2202027282623,
    Int.negSucc 3553044657194, Int.ofNat 4194718630007, Int.negSucc 5044540978191, Int.ofNat 5198113413435, Int.negSucc 5992878040856, Int.ofNat 5634450002301, Int.negSucc 5644172059662, Int.ofNat 4219879810668,
    Int.negSucc 2613183470601, Int.ofNat 219982472019, Int.ofNat 2864458156016, Int.negSucc 4982782675823, Int.ofNat 7542432957972, Int.negSucc 7216777730558, Int.ofNat 5983561936537, Int.negSucc 2209679841483,
    Int.negSucc 3294446240060, Int.ofNat 7080540944723, Int.negSucc 10169994725586, Int.ofNat 7493209110193, Int.negSucc 1010872379335, Int.negSucc 6126046628167, Int.ofNat 12221539630852, Int.negSucc 9273593905217,
    Int.negSucc 394335975767, Int.ofNat 9677334687464, Int.negSucc 13087762169134, Int.ofNat 4306875468318, Int.ofNat 9482309984873, Int.negSucc 12631583859111, Int.ofNat 1975217049730, Int.ofNat 8551064949305,
    Int.negSucc 6655718765215, Int.negSucc 579245144682, Int.ofNat 3382550961619, Int.negSucc 2574109650174, Int.ofNat 265309635868, Int.ofNat 1066648176471, Int.negSucc 628660403258, Int.ofNat 222748791629,
    Int.ofNat 3458243648, Int.negSucc 102090055060, Int.ofNat 48001373564, Int.negSucc 30278146365, Int.ofNat 9461770014, Int.negSucc 3184830480, Int.ofNat 674525339, Int.negSucc 133025912,
    Int.ofNat 33915313, Int.negSucc 5593051, Int.ofNat 673268, Int.negSucc 32751, Int.negSucc 11443, Int.ofNat 23594, Int.negSucc 2221, Int.ofNat 769,
    Int.negSucc 295, Int.ofNat 122, Int.negSucc 53, Int.ofNat 17, Int.negSucc 6, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 2229401221866, Int.negSucc 4624029418092, Int.ofNat 3833426801539, Int.negSucc 3617644382181, Int.ofNat 3106245034825, Int.negSucc 3907502302608, Int.ofNat 4512452290290, Int.negSucc 5442935261122,
    Int.ofNat 5023991749397, Int.negSucc 4221973480812, Int.ofNat 2642626319458, Int.negSucc 1131807962924, Int.negSucc 305688439643, Int.ofNat 1988590266949, Int.negSucc 3074328223303, Int.ofNat 4747894397230,
    Int.negSucc 5024669190830, Int.ofNat 5715473418661, Int.negSucc 4508346174432, Int.ofNat 3099317889118, Int.negSucc 512469361073, Int.negSucc 2761207558679, Int.ofNat 4903175410460, Int.negSucc 7141084916871,
    Int.ofNat 5978116998432, Int.negSucc 3505845083329, Int.negSucc 992666870549, Int.ofNat 6262390724472, Int.negSucc 7943693839246, Int.ofNat 6980368318784, Int.negSucc 1088626223583, Int.negSucc 6368534472770,
    Int.ofNat 9354978873016, Int.negSucc 6755184097089, Int.negSucc 1683089699145, Int.ofNat 9316166913465, Int.negSucc 8469178979593, Int.negSucc 266517270659, Int.ofNat 7910567442003, Int.negSucc 5594948138008,
    Int.negSucc 955179963748, Int.ofNat 3301960281225, Int.negSucc 2481843341258, Int.ofNat 265309633278, Int.ofNat 1076169966487, Int.negSucc 652940123399, Int.ofNat 248148251748, Int.negSucc 3722646736,
    Int.negSucc 106699497921, Int.ofNat 51689593941, Int.negSucc 33885212319, Int.ofNat 10888290795, Int.negSucc 3768397170, Int.ofNat 807214225, Int.negSucc 162419229, Int.ofNat 42607340,
    Int.negSucc 7165619, Int.ofNat 895468, Int.negSucc 68990, Int.negSucc 13350, Int.ofNat 32264, Int.negSucc 3194, Int.ofNat 1164, Int.negSucc 408,
    Int.ofNat 129, Int.negSucc 31, Int.negSucc 3, Int.ofNat 5, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 255974484684, Int.negSucc 499134995676, Int.ofNat 1105222519949, Int.negSucc 1480825803117, Int.ofNat 2107203662754, Int.negSucc 1882401230563, Int.ofNat 1954034625584, Int.negSucc 1525668683394,
    Int.ofNat 2256914649862, Int.negSucc 2506746907618, Int.ofNat 3704847326449, Int.negSucc 3655457806361, Int.ofNat 4203799969286, Int.negSucc 3360681762489, Int.ofNat 2947802467155, Int.negSucc 1489492473769,
    Int.ofNat 46865056467, Int.ofNat 1556292078195, Int.negSucc 3530631280274, Int.ofNat 4270820302947, Int.negSucc 5350711336248, Int.ofNat 4130297286935, Int.negSucc 2776191524161, Int.negSucc 153273281006,
    Int.ofNat 3370157402603, Int.negSucc 5188038765158, Int.ofNat 6360867125343, Int.negSucc 3834389560953, Int.ofNat 117378032894, Int.ofNat 4274745124690, Int.negSucc 7356851398835, Int.ofNat 5549587605302,
    Int.negSucc 925979007987, Int.negSucc 5040089987459, Int.ofNat 7710456730751, Int.negSucc 4224208283174, Int.negSucc 2229859598674, Int.ofNat 6847033540098, Int.negSucc 4194544970303, Int.negSucc 1451316735444,
    Int.ofNat 3130880474320, Int.negSucc 2217615614549, Int.ofNat 201297907753, Int.ofNat 1066648167833, Int.negSucc 652940118201, Int.ofNat 257026934197, Int.negSucc 7669778785, Int.negSucc 109449095244,
    Int.ofNat 54252802905, Int.negSucc 36705803202, Int.ofNat 12096222743, Int.negSucc 4295007768, Int.ofNat 931630603, Int.negSucc 191192090, Int.ofNat 51512102, Int.negSucc 8820267,
    Int.ofNat 1140172, Int.negSucc 115684, Int.negSucc 14699, Int.ofNat 41975, Int.negSucc 4098, Int.ofNat 1627, Int.negSucc 619, Int.ofNat 198,
    Int.negSucc 35, Int.negSucc 20, Int.ofNat 20, Int.negSucc 15, Int.ofNat 4, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1143797903101, Int.ofNat 2818728791587, Int.negSucc 2432856343526, Int.ofNat 3012334709226, Int.negSucc 2486163675447, Int.ofNat 2626129841517, Int.negSucc 1671473696051, Int.ofNat 1486383707914,
    Int.negSucc 657003639279, Int.ofNat 473778178762, Int.ofNat 212205936243, Int.negSucc 817449318301, Int.ofNat 1549770338672, Int.negSucc 2590017598955, Int.ofNat 2990307845699, Int.negSucc 3962338561832,
    Int.ofNat 3542140029624, Int.negSucc 3754327737039, Int.ofNat 2277998727471, Int.negSucc 1211397968538, Int.negSucc 828654795452, Int.ofNat 2755615431909, Int.negSucc 3858673160806, Int.ofNat 4884382712364,
    Int.negSucc 3462066999302, Int.ofNat 1877432152833, Int.ofNat 1350186765430, Int.negSucc 4143424777763, Int.ofNat 5088844198961, Int.negSucc 4617573634485, Int.ofNat 823637594948, Int.ofNat 2966602793937,
    Int.negSucc 5536755343445, Int.ofNat 5021773701311, Int.negSucc 603246229855, Int.negSucc 3464239755880, Int.ofNat 5369873305216, Int.negSucc 2655999498862, Int.negSucc 1916426321831, Int.ofNat 2857465837733,
    Int.negSucc 1817266191256, Int.ofNat 86564787688, Int.ofNat 1037010706981, Int.negSucc 628660400802, Int.ofNat 248148250153, Int.negSucc 7669778813, Int.negSucc 110360905646, Int.ofNat 55564927971,
    Int.negSucc 38502663684, Int.ofNat 12974369809, Int.negSucc 4715494857, Int.ofNat 1037177978, Int.negSucc 217019007, Int.ofNat 59945609, Int.negSucc 10442839, Int.ofNat 1392710,
    Int.negSucc 170043, Int.negSucc 16032, Int.ofNat 52651, Int.negSucc 4853, Int.ofNat 2013, Int.negSucc 835, Int.ofNat 307, Int.negSucc 70,
    Int.negSucc 21, Int.ofNat 30, Int.negSucc 23, Int.ofNat 9, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 948451669728, Int.ofNat 1810735903743, Int.negSucc 1935240416817, Int.ofNat 1867197951359, Int.negSucc 2160716082982, Int.ofNat 2199239357820, Int.negSucc 2757679722391, Int.ofNat 2733524797537,
    Int.negSucc 3301646430319, Int.ofNat 2938436662534, Int.negSucc 3392195650096, Int.ofNat 2687323781158, Int.negSucc 2922027246264, Int.ofNat 1839843749831, Int.negSucc 1583895990649, Int.ofNat 206189609811,
    Int.ofNat 644638789736, Int.negSucc 1864346327830, Int.ofNat 2967957056962, Int.negSucc 3250550327008, Int.ofNat 3773423675208, Int.negSucc 2506883799930, Int.ofNat 1674866905590, Int.ofNat 639938019796,
    Int.negSucc 2393164996278, Int.ofNat 3666508410757, Int.negSucc 4291417937517, Int.ofNat 2535175108443, Int.negSucc 661580912239, Int.negSucc 2490755104223, Int.ofNat 4272219097962, Int.negSucc 3888414795161,
    Int.ofNat 2028329221033, Int.ofNat 1836922709407, Int.negSucc 3770620309132, Int.ofNat 3626177371414, Int.negSucc 1197108157678, Int.negSucc 2211609232331, Int.ofNat 2479649916944, Int.negSucc 1334358633990,
    Int.negSucc 55655737791, Int.ofNat 984743830197, Int.negSucc 582043963370, Int.ofNat 222748797971, Int.negSucc 3722649991, Int.negSucc 109449093757, Int.ofNat 55564927487, Int.negSucc 39119750626,
    Int.ofNat 13436851989, Int.negSucc 4987237589, Int.ofNat 1114005754, Int.negSucc 237558118, Int.ofNat 67156036, Int.negSucc 11900260, Int.ofNat 1633813, Int.negSucc 228030,
    Int.negSucc 17341, Int.ofNat 63968, Int.negSucc 5582, Int.ofNat 2331, Int.negSucc 1010, Int.ofNat 413, Int.negSucc 120, Int.negSucc 8,
    Int.ofNat 35, Int.negSucc 30, Int.ofNat 14, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LL_bx0_p6 : List (List Int) := [
  [
    Int.ofNat 896841358626, Int.negSucc 2316117077287, Int.ofNat 1702551737690, Int.negSucc 2136086156338, Int.ofNat 1449446393930, Int.negSucc 1807059568336, Int.ofNat 1060941827417, Int.negSucc 1258301768759,
    Int.ofNat 401262622312, Int.negSucc 321353376835, Int.negSucc 572058125117, Int.ofNat 929405231574, Int.negSucc 1652188919486, Int.ofNat 2210851680953, Int.negSucc 2485916207758, Int.ofNat 3019162273350,
    Int.negSucc 2539960989898, Int.ofNat 2668970555428, Int.negSucc 1341529699375, Int.ofNat 781070660620, Int.ofNat 918960462832, Int.negSucc 1941155110814, Int.ofNat 2864082587337, Int.negSucc 3428551078251,
    Int.ofNat 2464966204462, Int.negSucc 1691282664249, Int.negSucc 694916470201, Int.ofNat 2175180921249, Int.negSucc 3347538919853, Int.ofNat 3378585124446, Int.negSucc 1366029202595, Int.negSucc 435423986696,
    Int.ofNat 2872334260820, Int.negSucc 3237336405251, Int.ofNat 1870135312181, Int.negSucc 8380641578, Int.negSucc 2251681403714, Int.ofNat 2014476959666, Int.negSucc 831405843766, Int.negSucc 197902515789,
    Int.ofNat 907679205762, Int.negSucc 516855860559, Int.ofNat 184301979742, Int.ofNat 3458243269, Int.negSucc 106699497690, Int.ofNat 54252802759, Int.negSucc 38502663635, Int.ofNat 13436852006,
    Int.negSucc 5081244847, Int.ofNat 1154497236, Int.negSucc 250796016, Int.ofNat 72433845, Int.negSucc 13059073, Int.ofNat 1841213, Int.negSucc 283720, Int.negSucc 18412,
    Int.ofNat 75136, Int.negSucc 6322, Int.ofNat 2626, Int.negSucc 1158, Int.ofNat 508, Int.negSucc 171, Int.ofNat 8, Int.ofNat 36,
    Int.negSucc 35, Int.ofNat 18, Int.negSucc 10, Int.ofNat 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 711486542977, Int.negSucc 1535770855779, Int.ofNat 1510939447948, Int.negSucc 1664445571753, Int.ofNat 1749947604621, Int.negSucc 1869240453415, Int.ofNat 2068180915270, Int.negSucc 2072284650848,
    Int.ofNat 2376286282264, Int.negSucc 2165500331755, Int.ofNat 2497711291092, Int.negSucc 1949193587633, Int.ofNat 2168959694455, Int.negSucc 1227469137987, Int.ofNat 1184995927789, Int.ofNat 33609417725,
    Int.negSucc 405953800982, Int.ofNat 1519444529075, Int.negSucc 2066433371652, Int.ofNat 2460154687008, Int.negSucc 2759913453868, Int.ofNat 1939110056081, Int.negSucc 1570363249505, Int.negSucc 192994018242,
    Int.ofNat 1081364936214, Int.negSucc 2400457764979, Int.ofNat 2846662048482, Int.negSucc 2180592576226, Int.ofNat 1401394745095, Int.ofNat 788985865845, Int.negSucc 1830194815111, Int.ofNat 2674210537003,
    Int.negSucc 2174537671465, Int.ofNat 379177017113, Int.ofNat 787906441562, Int.negSucc 2026600500006, Int.ofNat 1500035553745, Int.negSucc 369089702890, Int.negSucc 314934655392, Int.ofNat 806053725875,
    Int.negSucc 438399750930, Int.ofNat 137863175543, Int.ofNat 12600726935, Int.negSucc 102090060351, Int.ofNat 51689596672, Int.negSucc 36705804272, Int.ofNat 12974370157, Int.negSucc 4987237691,
    Int.ofNat 1154497260, Int.negSucc 255369443, Int.ofNat 75224866, Int.negSucc 13805624, Int.ofNat 1993620, Int.negSucc 330189, Int.negSucc 19173, Int.ofNat 85189,
    Int.negSucc 7010, Int.ofNat 2904, Int.negSucc 1289, Int.ofNat 592, Int.negSucc 220, Int.ofNat 26, Int.ofNat 34, Int.negSucc 38,
    Int.ofNat 22, Int.negSucc 12, Int.ofNat 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 635643780719, Int.ofNat 1723960389939, Int.negSucc 1217897399220, Int.ofNat 1626614808767, Int.negSucc 1042696016080, Int.ofNat 1394596469210, Int.negSucc 708626148469, Int.ofNat 972913271287,
    Int.negSucc 186911209026, Int.ofNat 319545318971, Int.ofNat 515896001869, Int.negSucc 554391187077, Int.ofNat 1303781048886, Int.negSucc 1500894525144, Int.ofNat 1928614479918, Int.negSucc 2178172201185,
    Int.ofNat 2010536871765, Int.negSucc 2117231540316, Int.ofNat 1219382738095, Int.negSucc 1007440840933, Int.negSucc 357565244508, Int.ofNat 834468325865, Int.negSucc 1884722849491, Int.ofNat 2220845460940,
    Int.negSucc 2042004609406, Int.ofNat 1768777251524, Int.negSucc 280615809205, Int.negSucc 447662885025, Int.ofNat 1849198288309, Int.negSucc 2081681725502, Int.ofNat 1713178844455, Int.negSucc 979726233877,
    Int.negSucc 641919588765, Int.ofNat 1161428586339, Int.negSucc 1597006015448, Int.ofNat 988594485865, Int.ofNat 4377015750, Int.negSucc 389133185965, Int.ofNat 683910900631, Int.negSucc 353025392485,
    Int.ofNat 89145787804, Int.ofNat 22144714004, Int.negSucc 95643462071, Int.ofNat 48001373868, Int.negSucc 33885212505, Int.ofNat 12096222826, Int.negSucc 4715494889, Int.ofNat 1114005774,
    Int.negSucc 250796018, Int.ofNat 75224866, Int.negSucc 14063467, Int.ofNat 2074393, Int.negSucc 361069, Int.negSucc 19654, Int.ofNat 93193, Int.negSucc 7585,
    Int.ofNat 3145, Int.negSucc 1404, Int.ofNat 669, Int.negSucc 267, Int.ofNat 45, Int.ofNat 31, Int.negSucc 41, Int.ofNat 25,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 456885409585, Int.ofNat 1195554662499, Int.negSucc 976314238710, Int.ofNat 1288984148901, Int.negSucc 1155736995486, Int.ofNat 1453982798805, Int.negSucc 1421251078364, Int.ofNat 1637113023396,
    Int.negSucc 1702625769812, Int.ofNat 1742557590621, Int.negSucc 1877446436511, Int.ofNat 1635566800851, Int.negSucc 1775987990199, Int.ofNat 1175418985072, Int.negSucc 1233071006502, Int.ofNat 305696294999,
    Int.negSucc 214614023198, Int.negSucc 808317010376, Int.ofNat 1016962066744, Int.negSucc 1690137128225, Int.ofNat 1845056884526, Int.negSucc 1696887919688, Int.ofNat 1580228825777, Int.negSucc 534416711071,
    Int.ofNat 139036665323, Int.ofNat 1122897925327, Int.negSucc 1416171659762, Int.ofNat 1763850473834, Int.negSucc 1516661180471, Int.ofNat 554488737955, Int.ofNat 6472697195, Int.negSucc 1124477558161,
    Int.ofNat 1171141417142, Int.negSucc 1068036071589, Int.ofNat 533800243359, Int.ofNat 261051504842, Int.negSucc 413461567158, Int.ofNat 549193421571, Int.negSucc 267423162805, Int.ofNat 43534015312,
    Int.ofNat 30562897198, Int.negSucc 87489538110, Int.ofNat 43382465654, Int.negSucc 30278142137, Int.ofNat 10888288606, Int.negSucc 4295006864, Int.ofNat 1037177650, Int.negSucc 237557956,
    Int.ofNat 72433828, Int.negSucc 13805620, Int.ofNat 2074392, Int.negSucc 371897, Int.negSucc 19888, Int.ofNat 98357, Int.negSucc 7994, Int.ofNat 3329,
    Int.negSucc 1493, Int.ofNat 733, Int.negSucc 307, Int.ofNat 64, Int.ofNat 28, Int.negSucc 44, Int.ofNat 29, Int.negSucc 17,
    Int.ofNat 4, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 604219510386, Int.negSucc 1477191388721, Int.ofNat 1174433843207, Int.negSucc 1430010693081, Int.ofNat 1062163711690, Int.negSucc 1310896938660, Int.ofNat 844031593525, Int.negSucc 1075435598758,
    Int.ofNat 486468739682, Int.negSucc 674996021794, Int.negSucc 25016008743, Int.negSucc 89468092167, Int.negSucc 646539707690, Int.ofNat 623174731347, Int.negSucc 1234051123503, Int.ofNat 1278794429508,
    Int.negSucc 1535283759127, Int.ofNat 1572993563512, Int.negSucc 1275822791888, Int.ofNat 1213366722837, Int.negSucc 374221071852, Int.ofNat 192305838745, Int.ofNat 808089753860, Int.negSucc 971772810794,
    Int.ofNat 1476620209925, Int.negSucc 1400606918219, Int.ofNat 974188764925, Int.negSucc 635763375035, Int.negSucc 354265687788, Int.ofNat 596840062740, Int.negSucc 1140480332804, Int.ofNat 935487965874,
    Int.negSucc 551242765674, Int.ofNat 175857230507, Int.ofNat 396937803345, Int.negSucc 391876715707, Int.ofNat 412634857104, Int.negSucc 187858961938, Int.ofNat 5265801074, Int.ofNat 36648191000,
    Int.negSucc 77909452597, Int.ofNat 38091221045, Int.negSucc 26172477342, Int.ofNat 9461769060, Int.negSucc 3768396984, Int.ofNat 931630772, Int.negSucc 217019272, Int.ofNat 67156512,
    Int.negSucc 13059069, Int.ofNat 1993619, Int.negSucc 361069, Int.negSucc 19888, Int.ofNat 100141, Int.negSucc 8210, Int.ofNat 3444, Int.negSucc 1556,
    Int.ofNat 780, Int.negSucc 342, Int.ofNat 80, Int.ofNat 24, Int.negSucc 47, Int.ofNat 31, Int.negSucc 19, Int.ofNat 5,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 101462800034, Int.negSucc 574128171498, Int.ofNat 252518815230, Int.negSucc 660952381228, Int.ofNat 398790560926, Int.negSucc 823335949873, Int.ofNat 630185548364, Int.negSucc 1032116922508,
    Int.ofNat 914860387341, Int.negSucc 1229735527713, Int.ofNat 1185961106925, Int.negSucc 1323506942253, Int.ofNat 1333802676540, Int.negSucc 1197237875332, Int.ofNat 1223495873333, Int.negSucc 758691557923,
    Int.ofNat 758135116309, Int.negSucc 27529582141, Int.negSucc 14420958322, Int.ofNat 775164666452, Int.negSucc 812880892287, Int.ofNat 1238689055549, Int.negSucc 1182316163278, Int.ofNat 990078560736,
    Int.negSucc 802466811622, Int.ofNat 88577163741, Int.ofNat 106381202999, Int.negSucc 790948231944, Int.ofNat 772312306873, Int.negSucc 857457673201, Int.ofNat 596764092288, Int.negSucc 139445008094,
    Int.negSucc 60776593817, Int.ofNat 424462439486, Int.negSucc 333819098792, Int.ofNat 284117052343, Int.negSucc 118762465827, Int.negSucc 23303431130, Int.ofNat 39772461262, Int.negSucc 67356322772,
    Int.ofNat 32435626824, Int.negSucc 21870788104, Int.ofNat 7936489919, Int.negSucc 3184833996, Int.ofNat 807214559, Int.negSucc 191191334, Int.ofNat 59944565, Int.negSucc 11898448,
    Int.ofNat 1841226, Int.negSucc 330192, Int.negSucc 19654, Int.ofNat 98357, Int.negSucc 8210, Int.ofNat 3483, Int.negSucc 1587, Int.ofNat 811,
    Int.negSucc 367, Int.ofNat 93, Int.ofNat 22, Int.negSucc 49, Int.ofNat 34, Int.negSucc 21, Int.ofNat 7, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 542540052183, Int.ofNat 1097423030546, Int.negSucc 1074971640031, Int.ofNat 1098775182081, Int.negSucc 1036338077418, Int.ofNat 1084291466241, Int.negSucc 945418219154, Int.ofNat 1020633422628,
    Int.negSucc 767944864029, Int.ofNat 863497788919, Int.negSucc 471618362032, Int.ofNat 572263677755, Int.negSucc 49712275757, Int.ofNat 138288076478, Int.ofNat 446501966213, Int.negSucc 377645710265,
    Int.ofNat 883137516548, Int.negSucc 821681178685, Int.ofNat 1061770181243, Int.negSucc 979663959920, Int.ofNat 816608837259, Int.negSucc 700486937963, Int.ofNat 177157586206, Int.negSucc 69768617620,
    Int.negSucc 526464297444, Int.ofNat 529908917410, Int.negSucc 810179411336, Int.ofNat 658067482175, Int.negSucc 463890234523, Int.ofNat 261472682920, Int.ofNat 137500548905, Int.negSucc 193924249355,
    Int.ofNat 382688277121, Int.negSucc 261046908186, Int.ofNat 175301564255, Int.negSucc 64271719046, Int.negSucc 41287082593, Int.ofNat 39806773523, Int.negSucc 56415223970, Int.ofNat 26749469611,
    Int.negSucc 17657616417, Int.ofNat 6424803768, Int.negSucc 2592542043, Int.ofNat 674527774, Int.negSucc 162422512, Int.ofNat 51515687, Int.negSucc 10445420, Int.ofNat 1638902,
    Int.negSucc 283728, Int.negSucc 19171, Int.ofNat 93193, Int.negSucc 7994, Int.ofNat 3444, Int.negSucc 1587, Int.ofNat 821, Int.negSucc 380,
    Int.ofNat 102, Int.ofNat 18, Int.negSucc 50, Int.ofNat 36, Int.negSucc 22, Int.ofNat 8, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 59217765594, Int.ofNat 73215147187, Int.ofNat 97081853022, Int.ofNat 114784800341, Int.ofNat 32540756666, Int.ofNat 195854296851, Int.negSucc 74949926434, Int.ofNat 309174115253,
    Int.negSucc 219479349541, Int.ofNat 436808820953, Int.negSucc 382025623011, Int.ofNat 544584969564, Int.negSucc 523529113677, Int.ofNat 581719110597, Int.negSucc 585205498034, Int.ofNat 493538724704,
    Int.negSucc 505665150016, Int.ofNat 253197102300, Int.negSucc 260125930651, Int.negSucc 94953683758, Int.ofNat 91698971222, Int.negSucc 412952845634, Int.ofNat 392185779497, Int.negSucc 518049963301,
    Int.ofNat 459789681246, Int.negSucc 318885974616, Int.ofNat 242678962813, Int.ofNat 53535927753, Int.negSucc 82536875614, Int.ofNat 301302819965, Int.negSucc 240425996048, Int.ofNat 245702638895,
    Int.negSucc 149393979638, Int.ofNat 34076870764, Int.ofNat 1951430514, Int.negSucc 74363131394, Int.ofNat 46078154938, Int.negSucc 51076670046, Int.ofNat 22768613851, Int.negSucc 14288258731,
    Int.ofNat 5095674555, Int.negSucc 2029002109, Int.ofNat 544074441, Int.negSucc 132952131, Int.ofNat 42571603, Int.negSucc 8771984, Int.ofNat 1358572, Int.negSucc 163019,
    Int.negSucc 18417, Int.ofNat 85190, Int.negSucc 7585, Int.ofNat 3329, Int.negSucc 1556, Int.ofNat 811, Int.negSucc 380, Int.ofNat 104,
    Int.ofNat 17, Int.negSucc 49, Int.ofNat 38, Int.negSucc 24, Int.ofNat 9, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LL_bx0_p7 : List (List Int) := [
  [
    Int.ofNat 227402251059, Int.negSucc 392882988028, Int.ofNat 455226808114, Int.negSucc 403053158207, Int.ofNat 453245530590, Int.negSucc 417499325131, Int.ofNat 439234362381, Int.negSucc 424102612162,
    Int.ofNat 398092142323, Int.negSucc 404924413374, Int.ofNat 312454181297, Int.negSucc 339375489712, Int.ofNat 170089118850, Int.negSucc 212412045577, Int.negSucc 23988111154, Int.negSucc 28133035757,
    Int.negSucc 234498592412, Int.ofNat 176302377575, Int.negSucc 392759855604, Int.ofNat 329425043056, Int.negSucc 418504615556, Int.ofNat 352777862004, Int.negSucc 272018526793, Int.ofNat 217504422685,
    Int.negSucc 10151375769, Int.negSucc 6548408206, Int.ofNat 215581536351, Int.negSucc 174210848986, Int.ofNat 262195358524, Int.negSucc 181079119658, Int.ofNat 132645598729, Int.negSucc 69147421663,
    Int.negSucc 19946623717, Int.ofNat 25844744289, Int.negSucc 68537246827, Int.ofNat 39388598186, Int.negSucc 39124828928, Int.ofNat 17326412549, Int.negSucc 10630490008, Int.ofNat 3813256187,
    Int.negSucc 1528664415, Int.ofNat 422192797, Int.negSucc 104994659, Int.ofNat 33871956, Int.negSucc 7099302, Int.ofNat 1103862, Int.negSucc 108928, Int.negSucc 27919,
    Int.ofNat 75144, Int.negSucc 7012, Int.ofNat 3146, Int.negSucc 1493, Int.ofNat 780, Int.negSucc 367, Int.ofNat 102, Int.ofNat 17,
    Int.negSucc 49, Int.ofNat 39, Int.negSucc 24, Int.ofNat 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 18617345192, Int.ofNat 35382996888, Int.negSucc 36790290752, Int.ofNat 34716186848, Int.negSucc 35221967479, Int.ofNat 32938189145, Int.negSucc 31864363629, Int.ofNat 29229591474,
    Int.negSucc 25775662919, Int.ofNat 22597785597, Int.negSucc 16089055009, Int.ofNat 12305511818, Int.negSucc 2632299302, Int.negSucc 1434421028, Int.ofNat 13258001773, Int.negSucc 16665988302,
    Int.ofNat 28116151019, Int.negSucc 29327893511, Int.ofNat 36684552701, Int.negSucc 34152451002, Int.ofNat 33990275753, Int.negSucc 27362937318, Int.ofNat 18979899156, Int.negSucc 10285854022,
    Int.negSucc 2518032002, Int.ofNat 9094557371, Int.negSucc 19257873904, Int.ofNat 19965806390, Int.negSucc 22023305053, Int.ofNat 17022850390, Int.negSucc 11859377476, Int.ofNat 5691257485,
    Int.ofNat 495846455, Int.negSucc 3236592524, Int.ofNat 5631453951, Int.negSucc 4740467454, Int.ofNat 4009127315, Int.negSucc 2367528174, Int.ofNat 1351961048, Int.negSucc 599420151,
    Int.ofNat 240956263, Int.negSucc 83315842, Int.ofNat 25327361, Int.negSucc 5596036, Int.ofNat 902336, Int.negSucc 116312, Int.ofNat 12411, Int.ofNat 1101,
    Int.negSucc 6324, Int.ofNat 2905, Int.negSucc 1404, Int.ofNat 733, Int.negSucc 342, Int.ofNat 93, Int.ofNat 18, Int.negSucc 49,
    Int.ofNat 39, Int.negSucc 25, Int.ofNat 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 13398777597, Int.negSucc 26954671912, Int.ofNat 26816730110, Int.negSucc 26963345951, Int.ofNat 26687471243, Int.negSucc 26605831026, Int.ofNat 25856871795, Int.negSucc 25154278123,
    Int.ofNat 23459533795, Int.negSucc 21633208058, Int.ofNat 18504013854, Int.negSucc 15113433440, Int.ofNat 10297879438, Int.negSucc 5280180458, Int.negSucc 861683170, Int.ofNat 6796462671,
    Int.negSucc 12954007570, Int.ofNat 18101206492, Int.negSucc 22074644295, Int.ofNat 24116791174, Int.negSucc 23697117272, Int.ofNat 20988506160, Int.negSucc 15629901225, Int.ofNat 8924477656,
    Int.negSucc 1127518520, Int.negSucc 5840024468, Int.ofNat 11331596960, Int.negSucc 14070615421, Int.ofNat 13914055166, Int.negSucc 11269426641, Int.ofNat 6975631432, Int.negSucc 2566714732,
    Int.negSucc 1037452281, Int.ofNat 2995105594, Int.negSucc 3444103126, Int.ofNat 2844173055, Int.negSucc 1878021485, Int.ofNat 1032362711, Int.negSucc 476081099, Int.ofNat 188767416,
    Int.negSucc 63211605, Int.ofNat 18786681, Int.negSucc 4169032, Int.ofNat 691098, Int.negSucc 93987, Int.ofNat 12203, Int.negSucc 2104, Int.negSucc 915,
    Int.ofNat 2622, Int.negSucc 1289, Int.ofNat 668, Int.negSucc 307, Int.ofNat 80, Int.ofNat 22, Int.negSucc 50, Int.ofNat 38,
    Int.negSucc 24, Int.ofNat 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 3117493926, Int.ofNat 6205752288, Int.negSucc 6250376568, Int.ofNat 6240804868, Int.negSucc 6252357882, Int.ofNat 6222701561, Int.negSucc 6109426763, Int.ofNat 5978019179,
    Int.negSucc 5613451872, Int.ofNat 5269006534, Int.negSucc 4521116232, Int.ofNat 3858448479, Int.negSucc 2652624631, Int.ofNat 1641652091, Int.negSucc 56553273, Int.negSucc 1166938576,
    Int.ofNat 2809305147, Int.negSucc 3886350277, Int.ofNat 5027600278, Int.negSucc 5451195963, Int.ofNat 5509419253, Int.negSucc 4907179128, Int.ofNat 3697679511, Int.negSucc 2226289919,
    Int.ofNat 327210220, Int.ofNat 1183755149, Int.negSucc 2600943849, Int.ofNat 3148669187, Int.negSucc 3212598699, Int.ofNat 2559285512, Int.negSucc 1582978917, Int.ofNat 579349986,
    Int.ofNat 276715939, Int.negSucc 678282501, Int.ofNat 798557847, Int.negSucc 623836162, Int.ofNat 412580474, Int.negSucc 214193427, Int.ofNat 96670011, Int.negSucc 35770163,
    Int.ofNat 11339229, Int.negSucc 3014481, Int.ofNat 506114, Int.negSucc 71062, Int.ofNat 10546, Int.negSucc 2319, Int.ofNat 279, Int.ofNat 778,
    Int.negSucc 1154, Int.ofNat 591, Int.negSucc 266, Int.ofNat 64, Int.ofNat 24, Int.negSucc 49, Int.ofNat 36, Int.negSucc 24,
    Int.ofNat 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 447899515, Int.negSucc 882655862, Int.ofNat 898520313, Int.negSucc 890125836, Int.ofNat 900293030, Int.negSucc 892385329, Int.ofNat 882063255, Int.negSucc 864344689,
    Int.ofNat 813571070, Int.negSucc 771217445, Int.ofNat 659226688, Int.negSucc 577520587, Int.ofNat 392311880, Int.negSucc 265909041, Int.ofNat 18904161, Int.ofNat 135619126,
    Int.negSucc 395626380, Int.ofNat 531377683, Int.negSucc 718784774, Int.ofNat 768084654, Int.negSucc 792195530, Int.ofNat 704917638, Int.negSucc 533637262, Int.ofNat 331684452,
    Int.negSucc 48166705, Int.negSucc 154291554, Int.ofNat 374497657, Int.negSucc 440512977, Int.ofNat 462115507, Int.negSucc 362804009, Int.ofNat 225681878, Int.negSucc 83651930,
    Int.negSucc 42355547, Int.ofNat 94628852, Int.negSucc 115444835, Int.ofNat 86732016, Int.negSucc 58418661, Int.ofNat 29215253, Int.negSucc 13251072, Int.ofNat 4699085,
    Int.negSucc 1463759, Int.ofNat 364072, Int.negSucc 50847, Int.ofNat 8018, Int.negSucc 1832, Int.ofNat 187, Int.ofNat 500, Int.negSucc 655,
    Int.ofNat 506, Int.negSucc 220, Int.ofNat 45, Int.ofNat 28, Int.negSucc 47, Int.ofNat 34, Int.negSucc 22, Int.ofNat 9,
    Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 47706074, Int.ofNat 93160651, Int.negSucc 95724814, Int.ofNat 94133679, Int.negSucc 95979424, Int.ofNat 94731707, Int.negSucc 94137191, Int.ofNat 92275803,
    Int.negSucc 86955865, Int.ofNat 83023049, Int.negSucc 70613245, Int.ofNat 63099199, Int.negSucc 42223107, Int.ofNat 30490110, Int.negSucc 2397839, Int.negSucc 12038958,
    Int.ofNat 41903075, Int.negSucc 54482587, Int.ofNat 76513399, Int.negSucc 80539330, Int.ofNat 84458653, Int.negSucc 74966329, Int.ofNat 56889158, Int.negSucc 36208053,
    Int.ofNat 5018995, Int.ofNat 15156440, Int.negSucc 40120613, Int.ofNat 45921438, Int.negSucc 49362792, Int.ofNat 38251252, Int.negSucc 23944641, Int.ofNat 9002875,
    Int.ofNat 4714904, Int.negSucc 9807320, Int.ofNat 12389023, Int.negSucc 9012310, Int.ofNat 6194941, Int.negSucc 3007358, Int.ofNat 1380203, Int.negSucc 475483,
    Int.ofNat 149150, Int.negSucc 36977, Int.ofNat 5547, Int.negSucc 1196, Int.negSucc 32, Int.ofNat 497, Int.negSucc 538, Int.ofNat 365,
    Int.negSucc 172, Int.ofNat 26, Int.ofNat 31, Int.negSucc 44, Int.ofNat 31, Int.negSucc 21, Int.ofNat 8, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 4042061, Int.negSucc 7823541, Int.ofNat 8111186, Int.negSucc 7917820, Int.ofNat 8134307, Int.negSucc 7992522, Int.ofNat 7980257, Int.negSucc 7820589,
    Int.ofNat 7373464, Int.negSucc 7082865, Int.ofNat 5988930, Int.negSucc 5445234, Int.ofNat 3581057, Int.negSucc 2726073, Int.ofNat 201576, Int.ofNat 855389,
    Int.negSucc 3558093, Int.ofNat 4465523, Int.negSucc 6493650, Int.ofNat 6727333, Int.negSucc 7162241, Int.ofNat 6335195, Int.negSucc 4813028, Int.ofNat 3125542,
    Int.negSucc 402999, Int.negSucc 1191472, Int.ofNat 3425931, Int.negSucc 3813742, Int.ofNat 4195729, Int.negSucc 3209299, Int.ofNat 2021929, Int.negSucc 771653,
    Int.negSucc 413703, Int.ofNat 806439, Int.negSucc 1055612, Int.ofNat 744822, Int.negSucc 523786, Int.ofNat 248422, Int.negSucc 117077, Int.ofNat 40759,
    Int.negSucc 13930, Int.ofNat 3929, Int.negSucc 623, Int.negSucc 212, Int.ofNat 486, Int.negSucc 458, Int.ofNat 286, Int.negSucc 120,
    Int.ofNat 9, Int.ofNat 34, Int.negSucc 41, Int.ofNat 29, Int.negSucc 19, Int.ofNat 7, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 279499, Int.ofNat 535787, Int.negSucc 560769, Int.ofNat 542913, Int.negSucc 562073, Int.ofNat 549341, Int.negSucc 550925, Int.ofNat 539415,
    Int.negSucc 508294, Int.ofNat 491035, Int.negSucc 411773, Int.ofNat 380847, Int.negSucc 244535, Int.ofNat 195727, Int.negSucc 10393, Int.negSucc 50076,
    Int.ofNat 249481, Int.negSucc 299942, Int.ofNat 451642, Int.negSucc 459247, Int.ofNat 496416, Int.negSucc 437182, Int.ofNat 332347, Int.negSucc 220462,
    Int.ofNat 26244, Int.ofNat 75379, Int.negSucc 238851, Int.ofNat 258226, Int.negSucc 291873, Int.ofNat 220996, Int.negSucc 141367, Int.ofNat 56474,
    Int.ofNat 27290, Int.negSucc 52177, Int.ofNat 72688, Int.negSucc 50515, Int.ofNat 37468, Int.negSucc 18476, Int.ofNat 9758, Int.negSucc 3978,
    Int.ofNat 1512, Int.negSucc 242, Int.negSucc 324, Int.ofNat 450, Int.negSucc 372, Int.ofNat 215, Int.negSucc 79, Int.negSucc 5,
    Int.ofNat 35, Int.negSucc 38, Int.ofNat 25, Int.negSucc 17, Int.ofNat 5, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LL_bx0_p8 : List (List Int) := [
  [
    Int.ofNat 16965, Int.negSucc 32263, Int.ofNat 34037, Int.negSucc 32734, Int.ofNat 34117, Int.negSucc 33209, Int.ofNat 33452, Int.negSucc 32749,
    Int.ofNat 30895, Int.negSucc 30018, Int.ofNat 25091, Int.negSucc 23576, Int.ofNat 14999, Int.negSucc 12557, Int.ofNat 798, Int.ofNat 2303,
    Int.negSucc 15102, Int.ofNat 17730, Int.negSucc 27727, Int.ofNat 28059, Int.negSucc 30994, Int.ofNat 27602, Int.negSucc 21510, Int.ofNat 15034,
    Int.negSucc 2848, Int.negSucc 3277, Int.ofNat 14227, Int.negSucc 15800, Int.ofNat 18948, Int.negSucc 15105, Int.ofNat 10631, Int.negSucc 5359,
    Int.negSucc 421, Int.ofNat 2675, Int.negSucc 4929, Int.ofNat 4138, Int.negSucc 3640, Int.ofNat 2270, Int.negSucc 1303, Int.ofNat 432,
    Int.ofNat 100, Int.negSucc 362, Int.ofNat 388, Int.negSucc 289, Int.ofNat 150, Int.negSucc 47, Int.negSucc 16, Int.ofNat 34,
    Int.negSucc 35, Int.ofNat 21, Int.negSucc 15, Int.ofNat 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.negSucc 2430, Int.ofNat 4760, Int.negSucc 4919, Int.ofNat 4888, Int.negSucc 5063, Int.ofNat 5072, Int.negSucc 5181, Int.ofNat 5170,
    Int.negSucc 5092, Int.ofNat 4961, Int.negSucc 4557, Int.ofNat 4194, Int.negSucc 3347, Int.ofNat 2676, Int.negSucc 1378, Int.ofNat 439,
    Int.ofNat 1104, Int.negSucc 2085, Int.ofNat 3415, Int.negSucc 4026, Int.ofNat 4549, Int.negSucc 4373, Int.ofNat 3714, Int.negSucc 2681,
    Int.ofNat 1091, Int.ofNat 267, Int.negSucc 1830, Int.ofNat 2593, Int.negSucc 3076, Int.ofNat 2701, Int.negSucc 1931, Int.ofNat 870,
    Int.ofNat 222, Int.negSucc 941, Int.ofNat 1346, Int.negSucc 1247, Int.ofNat 916, Int.negSucc 436, Int.ofNat 17, Int.ofNat 253,
    Int.negSucc 353, Int.ofNat 314, Int.negSucc 211, Int.ofNat 97, Int.negSucc 20, Int.negSucc 25, Int.ofNat 32, Int.negSucc 30,
    Int.ofNat 19, Int.negSucc 12, Int.ofNat 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 798, Int.negSucc 1596, Int.ofNat 1646, Int.negSucc 1688, Int.ofNat 1774, Int.negSucc 1840, Int.ofNat 1939, Int.negSucc 1998,
    Int.ofNat 2065, Int.negSucc 2066, Int.ofNat 2043, Int.negSucc 1928, Int.ofNat 1756, Int.negSucc 1483, Int.ofNat 1134, Int.negSucc 714,
    Int.ofNat 239, Int.ofNat 227, Int.negSucc 677, Int.ofNat 999, Int.negSucc 1213, Int.ofNat 1205, Int.negSucc 1039, Int.ofNat 678,
    Int.negSucc 234, Int.negSucc 228, Int.ofNat 596, Int.negSucc 768, Int.ofNat 724, Int.negSucc 453, Int.ofNat 65, Int.ofNat 334,
    Int.negSucc 619, Int.ofNat 698, Int.negSucc 590, Int.ofNat 332, Int.negSucc 50, Int.negSucc 180, Int.ofNat 296, Int.negSucc 307,
    Int.ofNat 235, Int.negSucc 142, Int.ofNat 55, Int.negSucc 1, Int.negSucc 27, Int.ofNat 29, Int.negSucc 27, Int.ofNat 15,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 195, Int.negSucc 398, Int.ofNat 371, Int.negSucc 358, Int.ofNat 309, Int.negSucc 273, Int.ofNat 201, Int.negSucc 145,
    Int.ofNat 50, Int.ofNat 23, Int.negSucc 136, Int.ofNat 219, Int.negSucc 338, Int.ofNat 418, Int.negSucc 520, Int.ofNat 580,
    Int.negSucc 643, Int.ofNat 666, Int.negSucc 672, Int.ofNat 648, Int.negSucc 595, Int.ofNat 525, Int.negSucc 417, Int.ofNat 300,
    Int.negSucc 151, Int.negSucc 4, Int.ofNat 172, Int.negSucc 339, Int.ofNat 474, Int.negSucc 576, Int.ofNat 594, Int.negSucc 544,
    Int.ofNat 403, Int.negSucc 217, Int.ofNat 12, Int.ofNat 152, Int.negSucc 256, Int.ofNat 278, Int.negSucc 240, Int.ofNat 163,
    Int.negSucc 87, Int.ofNat 22, Int.ofNat 11, Int.negSucc 29, Int.ofNat 25, Int.negSucc 22, Int.ofNat 11, Int.negSucc 8,
    Int.ofNat 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 478, Int.ofNat 957, Int.negSucc 955, Int.ofNat 951, Int.negSucc 943, Int.ofNat 930, Int.negSucc 904, Int.ofNat 868,
    Int.negSucc 811, Int.ofNat 735, Int.negSucc 627, Int.ofNat 498, Int.negSucc 332, Int.ofNat 147, Int.ofNat 65, Int.negSucc 282,
    Int.ofNat 505, Int.negSucc 700, Int.ofNat 855, Int.negSucc 951, Int.ofNat 959, Int.negSucc 886, Int.ofNat 710, Int.negSucc 473,
    Int.ofNat 171, Int.ofNat 123, Int.negSucc 395, Int.ofNat 579, Int.negSucc 666, Int.ofNat 632, Int.negSucc 505, Int.ofNat 315,
    Int.negSucc 110, Int.negSucc 67, Int.ofNat 181, Int.negSucc 232, Int.ofNat 216, Int.negSucc 168, Int.ofNat 102, Int.negSucc 45,
    Int.ofNat 1, Int.ofNat 18, Int.negSucc 26, Int.ofNat 22, Int.negSucc 18, Int.ofNat 8, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 303, Int.negSucc 614, Int.ofNat 616, Int.negSucc 624, Int.ofNat 627, Int.negSucc 635, Int.ofNat 633, Int.negSucc 629,
    Int.ofNat 610, Int.negSucc 582, Int.ofNat 528, Int.negSucc 463, Int.ofNat 365, Int.negSucc 256, Int.ofNat 116, Int.ofNat 25,
    Int.negSucc 185, Int.ofNat 322, Int.negSucc 448, Int.ofNat 523, Int.negSucc 553, Int.ofNat 515, Int.negSucc 419, Int.ofNat 268,
    Int.negSucc 88, Int.negSucc 94, Int.ofNat 247, Int.negSucc 341, Int.ofNat 362, Int.negSucc 312, Int.ofNat 204, Int.negSucc 79,
    Int.negSucc 38, Int.ofNat 113, Int.negSucc 147, Int.ofNat 131, Int.negSucc 97, Int.ofNat 50, Int.negSucc 15, Int.negSucc 12,
    Int.ofNat 19, Int.negSucc 23, Int.ofNat 17, Int.negSucc 14, Int.ofNat 5, Int.negSucc 4, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 81, Int.ofNat 158, Int.negSucc 168, Int.ofNat 168, Int.negSucc 182, Int.ofNat 188, Int.negSucc 203, Int.ofNat 208,
    Int.negSucc 220, Int.ofNat 219, Int.negSucc 224, Int.ofNat 211, Int.negSucc 197, Int.ofNat 167, Int.negSucc 136, Int.ofNat 88,
    Int.negSucc 43, Int.negSucc 8, Int.ofNat 53, Int.negSucc 92, Int.ofNat 113, Int.negSucc 117, Int.ofNat 99, Int.negSucc 68,
    Int.ofNat 19, Int.ofNat 21, Int.negSucc 62, Int.ofNat 73, Int.negSucc 71, Int.ofNat 41, Int.negSucc 4, Int.negSucc 35,
    Int.ofNat 60, Int.negSucc 71, Int.ofNat 59, Int.negSucc 40, Int.ofNat 12, Int.ofNat 3, Int.negSucc 18, Int.ofNat 18,
    Int.negSucc 20, Int.ofNat 13, Int.negSucc 10, Int.ofNat 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 37, Int.ofNat 70, Int.negSucc 69, Int.ofNat 63, Int.negSucc 58, Int.ofNat 48, Int.negSucc 40, Int.ofNat 26,
    Int.negSucc 13, Int.negSucc 3, Int.ofNat 20, Int.negSucc 39, Int.ofNat 57, Int.negSucc 75, Int.ofNat 89, Int.negSucc 104,
    Int.ofNat 110, Int.negSucc 116, Int.ofNat 110, Int.negSucc 107, Int.ofNat 89, Int.negSucc 74, Int.ofNat 48, Int.negSucc 30,
    Int.ofNat 3, Int.ofNat 15, Int.negSucc 36, Int.ofNat 48, Int.negSucc 61, Int.ofNat 63, Int.negSucc 63, Int.ofNat 53,
    Int.negSucc 42, Int.ofNat 23, Int.negSucc 9, Int.negSucc 7, Int.ofNat 14, Int.negSucc 19, Int.ofNat 17, Int.negSucc 16,
    Int.ofNat 9, Int.negSucc 7, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LL_bx0_p9 : List (List Int) := [
  [
    Int.ofNat 55, Int.negSucc 117, Int.ofNat 112, Int.negSucc 113, Int.ofNat 106, Int.negSucc 105, Int.ofNat 94, Int.negSucc 90,
    Int.ofNat 73, Int.negSucc 64, Int.ofNat 42, Int.negSucc 27, Int.negSucc 0, Int.ofNat 19, Int.negSucc 49, Int.ofNat 70,
    Int.negSucc 97, Int.ofNat 110, Int.negSucc 125, Int.ofNat 124, Int.negSucc 118, Int.ofNat 100, Int.negSucc 76, Int.ofNat 42,
    Int.negSucc 10, Int.negSucc 25, Int.ofNat 50, Int.negSucc 69, Int.ofNat 74, Int.negSucc 72, Int.ofNat 55, Int.negSucc 40,
    Int.ofNat 18, Int.negSucc 5, Int.negSucc 9, Int.ofNat 12, Int.negSucc 18, Int.ofNat 13, Int.negSucc 12, Int.ofNat 5,
    Int.negSucc 5, Int.ofNat 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 43, Int.ofNat 81, Int.negSucc 83, Int.ofNat 78, Int.negSucc 80, Int.ofNat 75, Int.negSucc 75, Int.ofNat 68,
    Int.negSucc 62, Int.ofNat 51, Int.negSucc 42, Int.ofNat 27, Int.negSucc 14, Int.negSucc 4, Int.ofNat 20, Int.negSucc 40,
    Int.ofNat 55, Int.negSucc 71, Int.ofNat 78, Int.negSucc 84, Int.ofNat 78, Int.negSucc 72, Int.ofNat 51, Int.negSucc 33,
    Int.ofNat 4, Int.ofNat 15, Int.negSucc 37, Int.ofNat 45, Int.negSucc 52, Int.ofNat 43, Int.negSucc 35, Int.ofNat 19,
    Int.negSucc 8, Int.negSucc 3, Int.ofNat 7, Int.negSucc 11, Int.ofNat 8, Int.negSucc 8, Int.ofNat 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 19, Int.negSucc 45, Int.ofNat 42, Int.negSucc 44, Int.ofNat 40, Int.negSucc 42, Int.ofNat 37, Int.negSucc 39,
    Int.ofNat 32, Int.negSucc 31, Int.ofNat 22, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3, Int.negSucc 9, Int.ofNat 16,
    Int.negSucc 28, Int.ofNat 33, Int.negSucc 42, Int.ofNat 40, Int.negSucc 42, Int.ofNat 34, Int.negSucc 29, Int.ofNat 14,
    Int.negSucc 4, Int.negSucc 9, Int.ofNat 17, Int.negSucc 24, Int.ofNat 24, Int.negSucc 23, Int.ofNat 15, Int.negSucc 10,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 5, Int.ofNat 3, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 11, Int.ofNat 17, Int.negSucc 20, Int.ofNat 16, Int.negSucc 19, Int.ofNat 16, Int.negSucc 18, Int.ofNat 15,
    Int.negSucc 16, Int.ofNat 12, Int.negSucc 12, Int.ofNat 6, Int.negSucc 7, Int.ofNat 0, Int.ofNat 1, Int.negSucc 8,
    Int.ofNat 9, Int.negSucc 16, Int.ofNat 15, Int.negSucc 19, Int.ofNat 16, Int.negSucc 17, Int.ofNat 10, Int.negSucc 7,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 10, Int.ofNat 8, Int.negSucc 12, Int.ofNat 7, Int.negSucc 7, Int.ofNat 1,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 1, Int.negSucc 8, Int.ofNat 5, Int.negSucc 8, Int.ofNat 5, Int.negSucc 7, Int.ofNat 4, Int.negSucc 7,
    Int.ofNat 4, Int.negSucc 6, Int.ofNat 2, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 5, Int.ofNat 3, Int.negSucc 6, Int.ofNat 4, Int.negSucc 7, Int.ofNat 3, Int.negSucc 5, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 4, Int.ofNat 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

def st_LL_bx0_M : List (List Int) := st_LL_bx0_p0 ++ st_LL_bx0_p1 ++ st_LL_bx0_p2 ++ st_LL_bx0_p3 ++ st_LL_bx0_p4 ++ st_LL_bx0_p5 ++ st_LL_bx0_p6 ++ st_LL_bx0_p7 ++ st_LL_bx0_p8 ++ st_LL_bx0_p9
def st_LL_bx0 : List (List Int) × Nat := (st_LL_bx0_M, 16525351266432337)
private theorem cert_LL_bx0_join :
    bTube2DEq (bsSum4IntTube2D st_LL_bxc0 st_LL_bxc1 st_LL_bxc2 st_LL_bxc3) st_LL_bx0 = true := by decide +kernel

theorem cert_LL_bx0 :
    bTube2DEq (fStageBCxHalf true 0 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) st_LL_bx0 = true := by
  unfold fStageBCxHalf
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LL_bxc0, eq_of_bTube2DEq cert_LL_bxc1, eq_of_bTube2DEq cert_LL_bxc2, eq_of_bTube2DEq cert_LL_bxc3]
  exact cert_LL_bx0_join

end TruthMines.UnconditionalPrimeGaps
