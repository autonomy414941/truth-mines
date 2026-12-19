import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2a2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc3_p0 : List (List Int) := [
  [
    Int.ofNat 3616161490354647, Int.negSucc 6232131746197233, Int.ofNat 3806922077782277, Int.negSucc 1242928222496217, Int.negSucc 382256392455278, Int.ofNat 810536426447421, Int.negSucc 498037517883059, Int.ofNat 64669812317009,
    Int.ofNat 149763528155639, Int.negSucc 144022682129965, Int.ofNat 59896859871380, Int.negSucc 200392892223, Int.negSucc 16236852551908, Int.ofNat 11402388586625, Int.negSucc 4577305284774, Int.ofNat 1303003041781,
    Int.negSucc 344055204982, Int.ofNat 99832539110, Int.negSucc 14972534917, Int.negSucc 8004242603, Int.ofNat 3798394927, Int.ofNat 1198501569, Int.negSucc 1619543427, Int.negSucc 149594319,
    Int.ofNat 756155379, Int.ofNat 2903768, Int.negSucc 166912197, Int.ofNat 348637589, Int.ofNat 91649135, Int.negSucc 127719185, Int.negSucc 13037580, Int.negSucc 174524673,
    Int.negSucc 146053212, Int.ofNat 24033319, Int.ofNat 1376419, Int.ofNat 98770958, Int.ofNat 199625124, Int.ofNat 22047307, Int.negSucc 142748709, Int.negSucc 92005065,
    Int.negSucc 3845936, Int.ofNat 24460235, Int.ofNat 37839582, Int.ofNat 31947811, Int.negSucc 2172071, Int.negSucc 22895689, Int.negSucc 13699359, Int.ofNat 893033,
    Int.ofNat 6002896, Int.ofNat 3901572, Int.ofNat 294485, Int.negSucc 956078, Int.negSucc 631432, Int.negSucc 271252, Int.ofNat 21193, Int.ofNat 94118,
    Int.ofNat 39915, Int.ofNat 15692, Int.negSucc 2666, Int.negSucc 4876, Int.negSucc 1606, Int.negSucc 772, Int.ofNat 144, Int.ofNat 96,
    Int.ofNat 79, Int.ofNat 29, Int.ofNat 9, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 844158522500753, Int.negSucc 1785988509163590, Int.ofNat 1936732607334799, Int.negSucc 1861090730638590, Int.ofNat 1426839215013073, Int.negSucc 777608784104940, Int.ofNat 198459242339901, Int.ofNat 116852018736756,
    Int.negSucc 172881026804462, Int.ofNat 100152255342463, Int.negSucc 22040805168015, Int.negSucc 13159790673438, Int.ofNat 15343116896803, Int.negSucc 7735632020557, Int.ofNat 2405710091555, Int.negSucc 533258768414,
    Int.ofNat 137357637837, Int.negSucc 44285545468, Int.ofNat 168564030, Int.ofNat 8087959155, Int.negSucc 2529365098, Int.negSucc 2102516624, Int.ofNat 1325830308, Int.ofNat 5413653,
    Int.negSucc 329011967, Int.ofNat 372145476, Int.ofNat 330003181, Int.ofNat 372804337, Int.negSucc 10986379, Int.negSucc 60869458, Int.negSucc 7544857, Int.negSucc 455363702,
    Int.negSucc 260746732, Int.ofNat 104073911, Int.negSucc 31894925, Int.ofNat 176773396, Int.ofNat 426060982, Int.ofNat 44459620, Int.negSucc 300812716, Int.negSucc 180807515,
    Int.negSucc 3271748, Int.ofNat 49633568, Int.ofNat 75999307, Int.ofNat 61182694, Int.negSucc 4003124, Int.negSucc 44443825, Int.negSucc 28829858, Int.ofNat 2217165,
    Int.ofNat 12831896, Int.ofNat 7061145, Int.ofNat 665190, Int.negSucc 1713985, Int.negSucc 1463986, Int.negSucc 456506, Int.ofNat 58079, Int.ofNat 152535,
    Int.ofNat 103055, Int.ofNat 22698, Int.negSucc 5342, Int.negSucc 7897, Int.negSucc 4604, Int.negSucc 835, Int.ofNat 38, Int.ofNat 267,
    Int.ofNat 141, Int.ofNat 59, Int.ofNat 19, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6710286067921326, Int.ofNat 11571315326554528, Int.negSucc 7068002497718573, Int.ofNat 2259658055068724, Int.ofNat 850956527434584, Int.negSucc 1730958223656835, Int.ofNat 1170065327979354, Int.negSucc 310064192230189,
    Int.negSucc 177464126990919, Int.ofNat 240461119073408, Int.negSucc 119845239391243, Int.ofNat 14544781972995, Int.ofNat 21968830457391, Int.negSucc 18463218144615, Int.ofNat 8007660562807, Int.negSucc 2352437774755,
    Int.ofNat 595080031686, Int.negSucc 168680573905, Int.ofNat 32011307249, Int.ofNat 8816810066, Int.negSucc 7076270878, Int.negSucc 1628086587, Int.ofNat 2561793197, Int.negSucc 438454731,
    Int.negSucc 641483808, Int.ofNat 614596622, Int.ofNat 407288532, Int.ofNat 255892039, Int.negSucc 28977100, Int.negSucc 14008204, Int.negSucc 27933900, Int.negSucc 480233501,
    Int.negSucc 235702505, Int.ofNat 116632838, Int.negSucc 39827457, Int.ofNat 184404816, Int.ofNat 429290785, Int.ofNat 29265479, Int.negSucc 307817529, Int.negSucc 174202441,
    Int.ofNat 1599835, Int.ofNat 50971936, Int.ofNat 76089802, Int.ofNat 59417548, Int.negSucc 5485965, Int.negSucc 44673553, Int.negSucc 28400849, Int.ofNat 2998227,
    Int.ofNat 13010848, Int.ofNat 6733012, Int.ofNat 583767, Int.negSucc 1718430, Int.negSucc 1484687, Int.negSucc 415277, Int.ofNat 65250, Int.ofNat 147438,
    Int.ofNat 105964, Int.ofNat 19318, Int.negSucc 5447, Int.negSucc 7630, Int.negSucc 4765, Int.negSucc 644, Int.negSucc 0, Int.ofNat 283,
    Int.ofNat 135, Int.ofNat 58, Int.ofNat 18, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2227506763398363, Int.ofNat 4708357397614839, Int.negSucc 5095904066683930, Int.ofNat 4886179319572373, Int.negSucc 3734017841997992, Int.ofNat 2018260611639786, Int.negSucc 489706005341740, Int.negSucc 340238312870914,
    Int.ofNat 482591947784352, Int.negSucc 282287832612794, Int.ofNat 67511465478162, Int.ofNat 31570243561521, Int.negSucc 40210860119443, Int.ofNat 20743649195495, Int.negSucc 6488026649968, Int.ofNat 1383510396418,
    Int.negSucc 328064329105, Int.ofNat 111656652114, Int.negSucc 7155973521, Int.negSucc 20152750078, Int.ofNat 6699898531, Int.ofNat 3104332841, Int.negSucc 3076740772, Int.negSucc 513249916,
    Int.ofNat 1559849695, Int.ofNat 75660283, Int.negSucc 336911850, Int.ofNat 663372187, Int.ofNat 149919679, Int.negSucc 253275332, Int.negSucc 57312422, Int.negSucc 365918364,
    Int.negSucc 250768661, Int.ofNat 62808878, Int.ofNat 7245571, Int.ofNat 226588168, Int.ofNat 389421579, Int.negSucc 224456, Int.negSucc 297351116, Int.negSucc 166182876,
    Int.ofNat 4790107, Int.ofNat 53018676, Int.ofNat 76271845, Int.ofNat 59455547, Int.negSucc 9689884, Int.negSucc 46768051, Int.negSucc 25141647, Int.ofNat 3732453,
    Int.ofNat 12240915, Int.ofNat 7194468, Int.ofNat 207505, Int.negSucc 1983587, Int.negSucc 1220341, Int.negSucc 472521, Int.ofNat 67368, Int.ofNat 186926,
    Int.ofNat 76555, Int.ofNat 26320, Int.negSucc 6342, Int.negSucc 9569, Int.negSucc 3083, Int.negSucc 1297, Int.ofNat 290, Int.ofNat 209,
    Int.ofNat 146, Int.ofNat 54, Int.ofNat 17, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5447599241012578, Int.negSucc 9428276185091196, Int.ofNat 5799153675666468, Int.negSucc 1785209386127892, Int.negSucc 995760574917343, Int.ofNat 1959943476538898, Int.negSucc 1578387757266695, Int.ofNat 743458884047580,
    Int.negSucc 111137535308047, Int.negSucc 136336421278238, Int.ofNat 130924447283850, Int.negSucc 56144918937339, Int.ofNat 6933334683585, Int.ofNat 6863055117059, Int.negSucc 5054610363748, Int.ofNat 1749390331306,
    Int.negSucc 374149614423, Int.ofNat 85220045322, Int.negSucc 35188141526, Int.ofNat 7066749392, Int.ofNat 3374635835, Int.negSucc 2995819057, Int.negSucc 41273662, Int.ofNat 667493061,
    Int.ofNat 82673302, Int.ofNat 42417373, Int.ofNat 294446031, Int.ofNat 488810353, Int.negSucc 96665433, Int.negSucc 118391214, Int.negSucc 27610337, Int.negSucc 461844066,
    Int.negSucc 214116187, Int.ofNat 124130312, Int.negSucc 8549804, Int.ofNat 222212894, Int.ofNat 398265664, Int.negSucc 26307200, Int.negSucc 315055240, Int.negSucc 151940218,
    Int.ofNat 16825275, Int.ofNat 56072894, Int.ofNat 76458110, Int.ofNat 54261876, Int.negSucc 13178737, Int.negSucc 46165150, Int.negSucc 24378232, Int.ofNat 5209997,
    Int.ofNat 12913510, Int.ofNat 6289566, Int.negSucc 40373, Int.negSucc 1873635, Int.negSucc 1307613, Int.negSucc 382869, Int.ofNat 100511, Int.ofNat 162113,
    Int.ofNat 86418, Int.ofNat 19362, Int.negSucc 7776, Int.negSucc 8147, Int.negSucc 3712, Int.negSucc 823, Int.ofNat 209, Int.ofNat 232,
    Int.ofNat 139, Int.ofNat 50, Int.ofNat 16, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2806067458267417, Int.negSucc 5930363401683189, Int.ofNat 6423564774610651, Int.negSucc 6179089301180176, Int.ofNat 4750884250256709, Int.negSucc 2590733759535727, Int.ofNat 633440545787395, Int.ofNat 458341416821362,
    Int.negSucc 668013707279147, Int.ofNat 415666225104966, Int.negSucc 124425639299300, Int.negSucc 22801148907287, Int.ofNat 46757108713009, Int.negSucc 26309250528764, Int.ofNat 8461730934523, Int.negSucc 1657135865255,
    Int.ofNat 303799582886, Int.negSucc 123135234460, Int.ofNat 23566351147, Int.ofNat 17574675146, Int.negSucc 10617744059, Int.negSucc 2102624575, Int.ofNat 3634907205, Int.negSucc 567086597,
    Int.negSucc 818488489, Int.ofNat 724769760, Int.ofNat 500351308, Int.ofNat 156186360, Int.negSucc 137602993, Int.ofNat 6705824, Int.negSucc 93418758, Int.negSucc 515503955,
    Int.negSucc 136237890, Int.ofNat 149972637, Int.negSucc 27316822, Int.ofNat 246405522, Int.ofNat 395576633, Int.negSucc 72486708, Int.negSucc 326542191, Int.negSucc 129684094,
    Int.ofNat 28914255, Int.ofNat 58800304, Int.ofNat 76222349, Int.ofNat 48447979, Int.negSucc 17519043, Int.negSucc 46015217, Int.negSucc 22702659, Int.ofNat 7214976,
    Int.ofNat 13232227, Int.ofNat 5301906, Int.negSucc 269872, Int.negSucc 1840331, Int.negSucc 1354761, Int.negSucc 267124, Int.ofNat 119558, Int.ofNat 143363,
    Int.ofNat 95179, Int.ofNat 9516, Int.negSucc 7861, Int.negSucc 7123, Int.negSucc 4291, Int.negSucc 209, Int.ofNat 50, Int.ofNat 292,
    Int.ofNat 116, Int.ofNat 49, Int.ofNat 14, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3958693723512819, Int.ofNat 6897876307517336, Int.negSucc 4307927411197500, Int.ofNat 1279547986275788, Int.ofNat 1030631419324705, Int.negSucc 2026589563945757, Int.ofNat 1848660247943252, Int.negSucc 1096567867077118,
    Int.ofNat 370064775731860, Int.ofNat 35385104723886, Int.negSucc 138172636419516, Int.ofNat 94928460841726, Int.negSucc 34694505253865, Int.ofNat 4232791686644, Int.ofNat 2420413696228, Int.negSucc 1296180360757,
    Int.ofNat 170626324693, Int.ofNat 20553322690, Int.ofNat 23310230666, Int.negSucc 22661713457, Int.ofNat 1774232457, Int.ofNat 4686557072, Int.negSucc 2119848412, Int.negSucc 993267022,
    Int.ofNat 1485083228, Int.ofNat 248484745, Int.negSucc 255789080, Int.ofNat 516675078, Int.ofNat 16345673, Int.negSucc 217825441, Int.negSucc 140408126, Int.negSucc 403922493,
    Int.negSucc 120085106, Int.ofNat 104936252, Int.ofNat 24508945, Int.ofNat 298236907, Int.ofNat 336893531, Int.negSucc 127577082, Int.negSucc 313155951, Int.negSucc 106639253,
    Int.ofNat 37984342, Int.ofNat 61599367, Int.ofNat 75159941, Int.ofNat 44414345, Int.negSucc 24324427, Int.negSucc 47392304, Int.negSucc 17752564, Int.ofNat 8920533,
    Int.ofNat 12287566, Int.ofNat 5227216, Int.negSucc 788886, Int.negSucc 2082080, Int.negSucc 1060432, Int.negSucc 275330, Int.ofNat 128124, Int.ofNat 176892,
    Int.ofNat 64463, Int.ofNat 13125, Int.negSucc 8726, Int.negSucc 8784, Int.negSucc 2545, Int.negSucc 712, Int.ofNat 319, Int.ofNat 224,
    Int.ofNat 119, Int.ofNat 44, Int.ofNat 12, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2593607947541492, Int.ofNat 5507398307538191, Int.negSucc 6027771641743968, Int.ofNat 5867266138697239, Int.negSucc 4568266407156388, Int.ofNat 2525205978745406, Int.negSucc 622623371745626, Int.negSucc 475495081651581,
    Int.ofNat 710976223311963, Int.negSucc 467223495857600, Int.ofNat 162149460407266, Int.ofNat 5452483328162, Int.negSucc 42591957784555, Int.ofNat 26358251537814, Int.negSucc 8528602274913, Int.ofNat 1343306794777,
    Int.negSucc 78667273578, Int.ofNat 83576046080, Int.negSucc 47894655551, Int.negSucc 5196050203, Int.ofNat 11118779393, Int.negSucc 1923877858, Int.negSucc 2194705563, Int.ofNat 1021754279,
    Int.ofNat 884807877, Int.negSucc 275476079, Int.ofNat 142995712, Int.ofNat 546713790, Int.negSucc 203949811, Int.negSucc 188372465, Int.negSucc 120710010, Int.negSucc 434344128,
    Int.negSucc 72737095, Int.ofNat 140702868, Int.ofNat 38219879, Int.ofNat 312469335, Int.ofNat 301077049, Int.negSucc 178654313, Int.negSucc 311415682, Int.negSucc 77413580,
    Int.ofNat 51524377, Int.ofNat 63947307, Int.ofNat 73583638, Int.ofNat 36308055, Int.negSucc 30847948, Int.negSucc 46132243, Int.negSucc 13939645, Int.ofNat 10745469,
    Int.ofNat 12126664, Int.ofNat 4278540, Int.negSucc 1272493, Int.negSucc 2022892, Int.negSucc 970853, Int.negSucc 208285, Int.ofNat 164388, Int.ofNat 164948,
    Int.ofNat 56619, Int.ofNat 9976, Int.negSucc 10809, Int.negSucc 7896, Int.negSucc 2248, Int.negSucc 578, Int.ofNat 394, Int.ofNat 193,
    Int.ofNat 119, Int.ofNat 36, Int.ofNat 11, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p1 : List (List Int) := [
  [
    Int.ofNat 2695933986662357, Int.negSucc 4769671247498727, Int.ofNat 3114521514673623, Int.negSucc 1001821040042494, Int.negSucc 832241042082039, Int.ofNat 1819971372807546, Int.negSucc 1841034253804329, Int.ofNat 1231631734017623,
    Int.negSucc 506477329794723, Int.ofNat 25868559940602, Int.ofNat 140911751677228, Int.negSucc 118446672973874, Int.ofNat 51637099355233, Int.negSucc 10606412740654, Int.negSucc 1167238254205, Int.ofNat 1078103304445,
    Int.ofNat 45915598551, Int.negSucc 157010337673, Int.negSucc 446670760, Int.ofNat 35387585292, Int.negSucc 8982844817, Int.negSucc 6129106028, Int.ofNat 4338163147, Int.ofNat 476722933,
    Int.negSucc 1115536488, Int.ofNat 434443766, Int.ofNat 756395605, Int.ofNat 56702525, Int.negSucc 392624453, Int.ofNat 26533215, Int.negSucc 170054436, Int.negSucc 510757969,
    Int.ofNat 35116049, Int.ofNat 189818348, Int.ofNat 20966065, Int.ofNat 321873722, Int.ofNat 271010534, Int.negSucc 236033813, Int.negSucc 308522598, Int.negSucc 40287379,
    Int.ofNat 65545034, Int.ofNat 65436555, Int.ofNat 70720545, Int.ofNat 24943399, Int.negSucc 36298754, Int.negSucc 43036000, Int.negSucc 10916298, Int.ofNat 12973980,
    Int.ofNat 12178673, Int.ofNat 2583864, Int.negSucc 1535381, Int.negSucc 1808793, Int.negSucc 1036853, Int.negSucc 44467, Int.ofNat 191022, Int.ofNat 124401,
    Int.ofNat 69985, Int.negSucc 3322, Int.negSucc 10955, Int.negSucc 5743, Int.negSucc 3168, Int.ofNat 280, Int.ofNat 161, Int.ofNat 259,
    Int.ofNat 90, Int.ofNat 33, Int.ofNat 9, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1946233296995318, Int.negSucc 4185520776015166, Int.ofNat 4705948255182936, Int.negSucc 4718246481255753, Int.ofNat 3795248151839584, Int.negSucc 2193016448650477, Int.ofNat 610707273651786, Int.ofNat 367985464220608,
    Int.negSucc 628595328912895, Int.ofNat 447998796809009, Int.negSucc 178642878617002, Int.ofNat 14140612891608, Int.ofNat 31842651037516, Int.negSucc 22152167635149, Int.ofNat 6732847462371, Int.negSucc 373003084482,
    Int.negSucc 316913343275, Int.negSucc 44111616647, Int.ofNat 97459710771, Int.negSucc 19075654414, Int.negSucc 13220547818, Int.ofNat 7355028193, Int.ofNat 844654988, Int.negSucc 2282275307,
    Int.ofNat 1108059617, Int.ofNat 741719843, Int.negSucc 176888014, Int.ofNat 108612500, Int.negSucc 108118348, Int.negSucc 123565615, Int.negSucc 306636022, Int.negSucc 362629550,
    Int.ofNat 117104099, Int.ofNat 120586613, Int.ofNat 66555414, Int.ofNat 378114836, Int.ofNat 174284581, Int.negSucc 306803975, Int.negSucc 266784027, Int.ofNat 105930,
    Int.ofNat 71227816, Int.ofNat 64708673, Int.ofNat 65840616, Int.ofNat 16451208, Int.negSucc 42948319, Int.negSucc 41649237, Int.negSucc 4236929, Int.ofNat 14736679,
    Int.ofNat 10308539, Int.ofNat 2009095, Int.negSucc 1908737, Int.negSucc 1959670, Int.negSucc 710177, Int.negSucc 7267, Int.ofNat 179919, Int.ofNat 147377,
    Int.ofNat 41307, Int.negSucc 3665, Int.negSucc 10106, Int.negSucc 6954, Int.negSucc 1609, Int.ofNat 10, Int.ofNat 304, Int.ofNat 221,
    Int.ofNat 78, Int.ofNat 30, Int.ofNat 6, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1862740034276183, Int.ofNat 3413365241100637, Int.negSucc 2495302773080658, Int.ofNat 1118921590547521, Int.ofNat 325428191173709, Int.negSucc 1326836952696742, Int.ofNat 1578461418258385, Int.negSucc 1188941689873513,
    Int.ofNat 563129161960308, Int.negSucc 81637811551769, Int.negSucc 118192959205041, Int.ofNat 117350829088327, Int.negSucc 55209805811466, Int.ofNat 12279443569603, Int.ofNat 856217613978, Int.negSucc 829155046462,
    Int.negSucc 383046844635, Int.ofNat 352161028874, Int.negSucc 36628142322, Int.negSucc 54199347682, Int.ofNat 21622516586, Int.ofNat 4357463970, Int.negSucc 6139450176, Int.ofNat 1008093754,
    Int.ofNat 2224092355, Int.negSucc 767208258, Int.negSucc 143966825, Int.ofNat 540580540, Int.negSucc 309137269, Int.negSucc 270712150, Int.negSucc 234750665, Int.negSucc 274344452,
    Int.ofNat 126174768, Int.ofNat 123971917, Int.ofNat 133226501, Int.ofNat 367063623, Int.ofNat 67555488, Int.negSucc 343343704, Int.negSucc 219640886, Int.ofNat 34481310,
    Int.ofNat 76265948, Int.ofNat 64165229, Int.ofNat 60222225, Int.ofNat 4456526, Int.negSucc 49177553, Int.negSucc 36609796, Int.ofNat 1913360, Int.ofNat 15360239,
    Int.ofNat 8955180, Int.ofNat 1098872, Int.negSucc 2399828, Int.negSucc 1801017, Int.negSucc 473904, Int.ofNat 12071, Int.ofNat 207125, Int.ofNat 139398,
    Int.ofNat 19161, Int.negSucc 1535, Int.negSucc 11997, Int.negSucc 6357, Int.negSucc 554, Int.negSucc 235, Int.ofNat 491, Int.ofNat 137,
    Int.ofNat 84, Int.ofNat 20, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1164141076924661, Int.ofNat 2563273554110799, Int.negSucc 3034281885121872, Int.ofNat 3236084190226815, Int.negSucc 2810275735048764, Int.ofNat 1826834770891066, Int.negSucc 708926252029271, Int.negSucc 98215432656448,
    Int.ofNat 414785224684779, Int.negSucc 360409950769821, Int.ofNat 177032245905444, Int.negSucc 38242404241793, Int.negSucc 13381940277587, Int.ofNat 13580812685879, Int.negSucc 3471775269397, Int.negSucc 857091424418,
    Int.ofNat 674682648165, Int.ofNat 64532035809, Int.negSucc 183080899751, Int.ofNat 53866378806, Int.ofNat 14134714128, Int.negSucc 15405093891, Int.ofNat 3383232327, Int.ofNat 2976175823,
    Int.negSucc 1677294751, Int.negSucc 185528431, Int.ofNat 1124128236, Int.negSucc 192799291, Int.negSucc 647119698, Int.ofNat 82657200, Int.negSucc 258667170, Int.negSucc 350021525,
    Int.ofNat 255378182, Int.ofNat 179987433, Int.ofNat 108393592, Int.ofNat 329985785, Int.ofNat 1680610, Int.negSucc 374525880, Int.negSucc 179208050, Int.ofNat 75363026,
    Int.ofNat 81054743, Int.ofNat 61006689, Int.ofNat 51684354, Int.negSucc 10796584, Int.negSucc 51373508, Int.negSucc 28926052, Int.ofNat 5679591, Int.ofNat 16254810,
    Int.ofNat 7982035, Int.negSucc 808669, Int.negSucc 2414073, Int.negSucc 1399976, Int.negSucc 518715, Int.ofNat 169262, Int.ofNat 219547, Int.ofNat 84501,
    Int.ofNat 32695, Int.negSucc 13528, Int.negSucc 11662, Int.negSucc 3433, Int.negSucc 1578, Int.ofNat 584, Int.ofNat 241, Int.ofNat 179,
    Int.ofNat 60, Int.ofNat 16, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1313970257563162, Int.negSucc 2521829312759276, Int.ofNat 2119447270054757, Int.negSucc 1320242800937367, Int.ofNat 262505738231115, Int.ofNat 661388100279045, Int.negSucc 1085819285573687, Int.ofNat 955790996946655,
    Int.negSucc 529845576302050, Int.ofNat 135455802366341, Int.ofNat 60474907743821, Int.negSucc 84946790424004, Int.ofNat 43573074089994, Int.negSucc 9813486057654, Int.negSucc 854363285191, Int.ofNat 455717147174,
    Int.ofNat 683236659372, Int.negSucc 484615662305, Int.ofNat 44575015437, Int.ofNat 79229471332, Int.negSucc 37790559800, Int.ofNat 741678705, Int.ofNat 7375696751, Int.negSucc 3328524002,
    Int.ofNat 35426038, Int.ofNat 1309793827, Int.negSucc 104284752, Int.negSucc 490301444, Int.negSucc 139260606, Int.negSucc 26341309, Int.negSucc 443205802, Int.negSucc 114017853,
    Int.ofNat 338940111, Int.ofNat 76818194, Int.ofNat 162406506, Int.ofNat 333678492, Int.negSucc 137561223, Int.negSucc 397268382, Int.negSucc 92203393, Int.ofNat 108431170,
    Int.ofNat 71993788, Int.ofNat 56385278, Int.ofNat 41552527, Int.negSucc 22792708, Int.negSucc 52941872, Int.negSucc 22068005, Int.ofNat 11852750, Int.ofNat 16044356,
    Int.ofNat 5331347, Int.negSucc 1560195, Int.negSucc 2400595, Int.negSucc 1318803, Int.negSucc 249695, Int.ofNat 218899, Int.ofNat 184893, Int.ofNat 85992,
    Int.ofNat 14234, Int.negSucc 16496, Int.negSucc 8834, Int.negSucc 3772, Int.negSucc 661, Int.ofNat 585, Int.ofNat 202, Int.ofNat 180,
    Int.ofNat 34, Int.ofNat 16, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 498571599950333, Int.negSucc 1153203143037067, Int.ofNat 1512905865621823, Int.negSucc 1813718436134397, Int.ofNat 1800684798477951, Int.negSucc 1397388974705638, Int.ofNat 762162870466849, Int.negSucc 173933638749371,
    Int.negSucc 162518312929802, Int.ofNat 228767598729388, Int.negSucc 147001063997163, Int.ofNat 51573647639607, Int.negSucc 3519130264358, Int.negSucc 4719069367893, Int.ofNat 500129051696, Int.ofNat 1533239064072,
    Int.negSucc 724627718702, Int.negSucc 138466554113, Int.ofNat 230855522430, Int.negSucc 60168045466, Int.negSucc 21430421860, Int.ofNat 21062589292, Int.negSucc 5979552600, Int.negSucc 1479502256,
    Int.ofNat 3341387836, Int.negSucc 854114651, Int.negSucc 573248702, Int.ofNat 256101186, Int.negSucc 230580925, Int.negSucc 293517941, Int.negSucc 301602050, Int.ofNat 74888068,
    Int.ofNat 284340355, Int.ofNat 58366225, Int.ofNat 241473031, Int.ofNat 247501725, Int.negSucc 272085062, Int.negSucc 360218319, Int.negSucc 4376756, Int.ofNat 122070057,
    Int.ofNat 61871720, Int.ofNat 52239424, Int.ofNat 28699887, Int.negSucc 34692466, Int.negSucc 51933842, Int.negSucc 13198626, Int.ofNat 17335055, Int.ofNat 14288052,
    Int.ofNat 2707098, Int.negSucc 1936525, Int.negSucc 2471187, Int.negSucc 1123459, Int.ofNat 60076, Int.ofNat 180859, Int.ofNat 174458, Int.ofNat 86942,
    Int.negSucc 15073, Int.negSucc 9502, Int.negSucc 8996, Int.negSucc 3859, Int.ofNat 843, Int.ofNat 7, Int.ofNat 430, Int.ofNat 73,
    Int.ofNat 44, Int.ofNat 8, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 890749861429424, Int.ofNat 1784500894659979, Int.negSucc 1686349970035248, Int.ofNat 1302891701639350, Int.negSucc 625606024919307, Int.negSucc 100735105030903, Int.ofNat 563106713498740, Int.negSucc 629453782907708,
    Int.ofNat 418262611550895, Int.negSucc 156645866184926, Int.negSucc 2351688069275, Int.ofNat 42930148836666, Int.negSucc 25994670029659, Int.ofNat 5938226575111, Int.ofNat 736869797466, Int.negSucc 120425426217,
    Int.negSucc 732963630010, Int.ofNat 434048228625, Int.negSucc 5373819550, Int.negSucc 88652333648, Int.ofNat 33542337934, Int.ofNat 1983189357, Int.negSucc 6433746480, Int.ofNat 4640166587,
    Int.negSucc 752351732, Int.negSucc 1265960852, Int.ofNat 1057230014, Int.negSucc 318153459, Int.negSucc 619884446, Int.ofNat 17984623, Int.negSucc 215516983, Int.ofNat 68898453,
    Int.ofNat 321163092, Int.ofNat 100246064, Int.ofNat 223698595, Int.ofNat 119394896, Int.negSucc 342509562, Int.negSucc 292471218, Int.ofNat 64795045, Int.ofNat 127726176,
    Int.ofNat 51115855, Int.ofNat 46280580, Int.ofNat 14697505, Int.negSucc 47868742, Int.negSucc 46241914, Int.negSucc 1330011, Int.ofNat 18979124, Int.ofNat 11816563,
    Int.ofNat 1298115, Int.negSucc 3081629, Int.negSucc 2215535, Int.negSucc 575497, Int.ofNat 18012, Int.ofNat 248499, Int.ofNat 178551, Int.ofNat 28512,
    Int.negSucc 3785, Int.negSucc 14536, Int.negSucc 8915, Int.negSucc 791, Int.negSucc 104, Int.ofNat 519, Int.ofNat 248, Int.ofNat 75,
    Int.ofNat 33, Int.ofNat 3, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 70272842749776, Int.ofNat 217678261913308, Int.negSucc 436752792323252, Int.ofNat 730818178195794, Int.negSucc 954416074365933, Int.ofNat 956440756081979, Int.negSucc 706898407337529, Int.ofNat 336145396765408,
    Int.negSucc 31070098146052, Int.negSucc 106652173637797, Int.ofNat 104755412774894, Int.negSucc 52381197641977, Int.ofNat 13798719876650, Int.negSucc 1415883261866, Int.ofNat 1169928543990, Int.negSucc 1525302751628,
    Int.ofNat 560351899236, Int.ofNat 163237242934, Int.negSucc 192347439323, Int.ofNat 30082564488, Int.ofNat 26080925438, Int.negSucc 13640706314, Int.ofNat 2954368999, Int.ofNat 1277188234,
    Int.negSucc 2233072386, Int.ofNat 1127876694, Int.ofNat 435614399, Int.negSucc 1092906066, Int.negSucc 128357623, Int.ofNat 102600910, Int.negSucc 305573348, Int.ofNat 236052290,
    Int.ofNat 337674192, Int.ofNat 49415829, Int.ofNat 211977524, Int.ofNat 8922793, Int.negSucc 405133629, Int.negSucc 203343617, Int.ofNat 138129032, Int.ofNat 117629907,
    Int.ofNat 35612153, Int.ofNat 40202086, Int.negSucc 2667724, Int.negSucc 56203481, Int.negSucc 35898003, Int.ofNat 8160128, Int.ofNat 19698965, Int.ofNat 9276227,
    Int.negSucc 975536, Int.negSucc 3528630, Int.negSucc 1610055, Int.negSucc 353384, Int.ofNat 92520, Int.ofNat 304429, Int.ofNat 120496, Int.ofNat 10237,
    Int.negSucc 2787, Int.negSucc 19728, Int.negSucc 4745, Int.negSucc 279, Int.negSucc 215, Int.ofNat 806, Int.ofNat 42, Int.ofNat 117,
    Int.ofNat 5, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p2 : List (List Int) := [
  [
    Int.ofNat 544309569163075, Int.negSucc 1126761977559127, Int.ofNat 1163750286471682, Int.negSucc 1047104547886303, Int.ofNat 709394224672993, Int.negSucc 250805278292287, Int.negSucc 133424852798810, Int.ofNat 305214479636927,
    Int.negSucc 272151225694720, Int.ofNat 147035604101052, Int.negSucc 41014056226924, Int.negSucc 4628276791077, Int.ofNat 8440351690290, Int.negSucc 1740939675411, Int.negSucc 882936936249, Int.ofNat 105074237155,
    Int.ofNat 520188870119, Int.negSucc 288113369935, Int.negSucc 14663716510, Int.ofNat 58777981983, Int.negSucc 11400115445, Int.negSucc 2710936850, Int.ofNat 724058043, Int.negSucc 1416228943,
    Int.ofNat 1685398031, Int.ofNat 436761496, Int.negSucc 1282386250, Int.negSucc 342613376, Int.ofNat 351482483, Int.negSucc 292086304, Int.negSucc 209089749, Int.ofNat 502683939,
    Int.ofNat 214267406, Int.negSucc 23770195, Int.ofNat 237190213, Int.negSucc 113930242, Int.negSucc 454786667, Int.negSucc 79239472, Int.ofNat 203567247, Int.ofNat 86672880,
    Int.ofNat 19278598, Int.ofNat 32077890, Int.negSucc 20136183, Int.negSucc 56888305, Int.negSucc 24860566, Int.ofNat 15457489, Int.ofNat 20797336, Int.ofNat 5130038,
    Int.negSucc 3505574, Int.negSucc 2622722, Int.negSucc 1320896, Int.negSucc 305374, Int.ofNat 397603, Int.ofNat 195447, Int.ofNat 75060, Int.ofNat 30900,
    Int.negSucc 32194, Int.negSucc 9323, Int.negSucc 2972, Int.negSucc 1626, Int.ofNat 1409, Int.ofNat 53, Int.ofNat 245, Int.ofNat 32,
    Int.ofNat 10, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 133554482543401, Int.ofNat 246604926647111, Int.negSucc 149125436489104, Int.negSucc 67697863943986, Int.ofNat 347563578711633, Int.negSucc 541960257648657, Int.ofNat 536981955411669, Int.negSucc 357243908325631,
    Int.ofNat 134609981315671, Int.ofNat 11696461037131, Int.negSucc 54254588925889, Int.ofNat 37931492428589, Int.negSucc 14164329896862, Int.ofNat 3278853980823, Int.negSucc 1402256073217, Int.ofNat 1143051742008,
    Int.negSucc 409384007713, Int.negSucc 88607879096, Int.ofNat 105986911736, Int.negSucc 9493602429, Int.negSucc 6934310476, Int.negSucc 2677745547, Int.negSucc 841978887, Int.ofNat 4270997109,
    Int.negSucc 455709689, Int.negSucc 1948877116, Int.ofNat 169543995, Int.ofNat 249866607, Int.negSucc 289306415, Int.negSucc 276720150, Int.ofNat 217254744, Int.ofNat 438341994,
    Int.ofNat 31254948, Int.ofNat 86206914, Int.ofNat 180737240, Int.negSucc 324737191, Int.negSucc 386141259, Int.ofNat 90582583, Int.ofNat 203020218, Int.ofNat 38524114,
    Int.ofNat 15626809, Int.ofNat 25192852, Int.negSucc 36594920, Int.negSucc 57597004, Int.negSucc 9840578, Int.ofNat 24389492, Int.ofNat 16202864, Int.ofNat 739191,
    Int.negSucc 3484093, Int.negSucc 2654344, Int.negSucc 986155, Int.ofNat 196625, Int.ofNat 285923, Int.ofNat 166975, Int.ofNat 86125, Int.negSucc 17200,
    Int.negSucc 21888, Int.negSucc 6417, Int.negSucc 4364, Int.ofNat 878, Int.ofNat 673, Int.ofNat 154, Int.ofNat 212, Int.negSucc 11,
    Int.ofNat 20, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 284511682640941, Int.ofNat 603882481426891, Int.negSucc 673097141643523, Int.ofNat 694095093654641, Int.negSucc 596600318289410, Int.ofNat 381234422721434, Int.negSucc 128084855273027, Int.negSucc 59687059935312,
    Int.ofNat 130013493484579, Int.negSucc 107312402136336, Int.ofNat 54098400528363, Int.negSucc 16304817733242, Int.ofNat 2667704781312, Int.negSucc 1124850293495, Int.ofNat 1106351885572, Int.negSucc 282267420001,
    Int.negSucc 244375761506, Int.ofNat 176914627686, Int.negSucc 18287577358, Int.negSucc 5705728264, Int.negSucc 2823639701, Int.negSucc 8849143830, Int.ofNat 11879798866, Int.ofNat 16928277,
    Int.negSucc 5754567252, Int.ofNat 1520829458, Int.ofNat 1180457599, Int.negSucc 1177726423, Int.negSucc 206753127, Int.ofNat 289617508, Int.ofNat 196210872, Int.ofNat 270044371,
    Int.ofNat 77196294, Int.ofNat 105122916, Int.negSucc 18452236, Int.negSucc 402648959, Int.negSucc 222243244, Int.ofNat 190066089, Int.ofNat 162659901, Int.ofNat 8173793,
    Int.ofNat 17515784, Int.ofNat 10115723, Int.negSucc 53508545, Int.negSucc 48020580, Int.ofNat 7871637, Int.ofNat 26437198, Int.ofNat 10266326, Int.negSucc 1687641,
    Int.negSucc 3877406, Int.negSucc 2437452, Int.negSucc 221142, Int.ofNat 318752, Int.ofNat 173860, Int.ofNat 215277, Int.ofNat 28367, Int.negSucc 38939,
    Int.negSucc 3671, Int.negSucc 13040, Int.negSucc 551, Int.ofNat 1734, Int.negSucc 320, Int.ofNat 677, Int.negSucc 81, Int.ofNat 63,
    Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 198221418762433, Int.negSucc 408880962642447, Int.ofNat 394779867817463, Int.negSucc 267402916659259, Int.ofNat 25206457154768, Int.ofNat 219458266102094, Int.negSucc 336881264154305, Int.ofNat 292392254988583,
    Int.negSucc 159818405131026, Int.ofNat 40592107206496, Int.ofNat 15646414843611, Int.negSucc 21330599545366, Int.ofNat 10387906990820, Int.negSucc 2947401830497, Int.ofNat 1035036223761, Int.negSucc 755886347246,
    Int.ofNat 340230645894, Int.negSucc 14818995851, Int.negSucc 40807967210, Int.ofNat 21393814501, Int.negSucc 24386702612, Int.ofNat 15924240419, Int.ofNat 7284587292, Int.negSucc 13299878289,
    Int.ofNat 2247202574, Int.ofNat 4085318623, Int.negSucc 2692033609, Int.negSucc 752790997, Int.ofNat 1047643086, Int.negSucc 133333090, Int.ofNat 90577407, Int.ofNat 461886123,
    Int.negSucc 48812203, Int.negSucc 27436964, Int.negSucc 72045430, Int.negSucc 393733096, Int.negSucc 105721356, Int.ofNat 263711269, Int.ofNat 124968181, Int.negSucc 25946730,
    Int.ofNat 14415815, Int.negSucc 6739385, Int.negSucc 61486044, Int.negSucc 30148969, Int.ofNat 20266526, Int.ofNat 23982311, Int.ofNat 6000642, Int.negSucc 4478426,
    Int.negSucc 4267785, Int.negSucc 1000190, Int.ofNat 30008, Int.ofNat 177810, Int.ofNat 348004, Int.ofNat 101844, Int.negSucc 20620, Int.negSucc 6088,
    Int.negSucc 22543, Int.negSucc 4547, Int.ofNat 1757, Int.negSucc 356, Int.ofNat 940, Int.ofNat 57, Int.ofNat 53, Int.ofNat 22,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 91147913538195, Int.negSucc 195292089007570, Int.ofNat 243090331826045, Int.negSucc 324798837531395, Int.ofNat 394133281817560, Int.negSucc 383418313062849, Int.ofNat 271330003149321, Int.negSucc 111682957462399,
    Int.negSucc 13731650880492, Int.ofNat 63399755682600, Int.negSucc 54604948502462, Int.ofNat 28289810613342, Int.negSucc 10262383965598, Int.ofNat 3385078115896, Int.negSucc 1432113696411, Int.ofNat 489724373375,
    Int.ofNat 36363151896, Int.negSucc 127735924778, Int.ofNat 69013882189, Int.negSucc 30759710529, Int.negSucc 978984172, Int.ofNat 27855780721, Int.negSucc 21319696312, Int.negSucc 2907058349,
    Int.ofNat 10877684340, Int.negSucc 3820499450, Int.negSucc 2942850123, Int.ofNat 2193065891, Int.ofNat 215234977, Int.negSucc 588411227, Int.ofNat 646499456, Int.ofNat 248914335,
    Int.negSucc 269503673, Int.ofNat 78229888, Int.negSucc 187830429, Int.negSucc 416430721, Int.ofNat 106917077, Int.ofNat 307779718, Int.ofNat 23711020, Int.negSucc 46718692,
    Int.ofNat 25886651, Int.negSucc 25422329, Int.negSucc 63878018, Int.negSucc 10176166, Int.ofNat 30153088, Int.ofNat 19374286, Int.negSucc 263456, Int.negSucc 6069879,
    Int.negSucc 2949065, Int.negSucc 261527, Int.ofNat 64523, Int.ofNat 316897, Int.ofNat 301334, Int.ofNat 7935, Int.negSucc 7362, Int.negSucc 14975,
    Int.negSucc 22937, Int.ofNat 3457, Int.negSucc 407, Int.ofNat 301, Int.ofNat 979, Int.negSucc 247, Int.ofNat 175, Int.negSucc 41,
    Int.ofNat 12, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 164362976744513, Int.ofNat 347130631974877, Int.negSucc 370634758696221, Int.ofNat 336106797282755, Int.negSucc 214011580550286, Int.ofNat 43282688169652, Int.ofNat 97397100090242, Int.negSucc 152715396803656,
    Int.ofNat 127717240194739, Int.negSucc 69851270865548, Int.ofNat 23473861776359, Int.negSucc 2863978808735, Int.negSucc 1008105563484, Int.ofNat 355228384251, Int.negSucc 174681335160, Int.ofNat 345044610784,
    Int.negSucc 260795861903, Int.ofNat 79067867540, Int.ofNat 10826388398, Int.negSucc 41001979505, Int.ofNat 46322690204, Int.negSucc 17301815944, Int.negSucc 17314211031, Int.ofNat 19774245271,
    Int.negSucc 2380159778, Int.negSucc 7677000241, Int.ofNat 3725682313, Int.ofNat 1278566047, Int.negSucc 1496208642, Int.ofNat 463733377, Int.ofNat 742352433, Int.negSucc 296981623,
    Int.negSucc 127952915, Int.ofNat 102016218, Int.negSucc 404371708, Int.negSucc 254220600, Int.ofNat 328468557, Int.ofNat 221984841, Int.negSucc 78160951, Int.negSucc 21707251,
    Int.ofNat 28579027, Int.negSucc 50762448, Int.negSucc 53186717, Int.ofNat 11142594, Int.ofNat 34097450, Int.ofNat 12233041, Int.negSucc 6813458, Int.negSucc 5513390,
    Int.negSucc 833415, Int.negSucc 506891, Int.ofNat 309275, Int.ofNat 540954, Int.ofNat 4162, Int.ofNat 53426, Int.negSucc 1791, Int.negSucc 53869,
    Int.ofNat 8081, Int.negSucc 3209, Int.negSucc 487, Int.ofNat 2444, Int.negSucc 712, Int.ofNat 416, Int.negSucc 74, Int.ofNat 12,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16332212305113, Int.negSucc 37119220202279, Int.ofNat 24370273749808, Int.ofNat 44856017057159, Int.negSucc 157787147975218, Int.ofNat 245112329606453, Int.negSucc 245903611612815, Int.ofNat 165336854051522,
    Int.negSucc 63159907702250, Int.negSucc 4726771518021, Int.ofNat 25261193296323, Int.negSucc 18828215391502, Int.ofNat 8391455735560, Int.negSucc 2913997633653, Int.ofNat 1148466808330, Int.negSucc 464820318749,
    Int.ofNat 55321849671, Int.ofNat 93332978506, Int.negSucc 84919266964, Int.ofNat 39893064899, Int.ofNat 9597853251, Int.negSucc 37282034097, Int.ofNat 22156596332, Int.ofNat 6415124131,
    Int.negSucc 14798623683, Int.ofNat 3863671760, Int.ofNat 3988520824, Int.negSucc 2682473065, Int.negSucc 6902651, Int.ofNat 1149615282, Int.negSucc 77703211, Int.negSucc 290415350,
    Int.ofNat 56169733, Int.negSucc 158344275, Int.negSucc 412106978, Int.ofNat 64905175, Int.ofNat 371199972, Int.ofNat 56792644, Int.negSucc 100486467, Int.ofNat 16258013,
    Int.ofNat 6916034, Int.negSucc 67796645, Int.negSucc 32531723, Int.ofNat 33082804, Int.ofNat 30658205, Int.negSucc 696628, Int.negSucc 7988809, Int.negSucc 2924262,
    Int.negSucc 1151501, Int.ofNat 254903, Int.ofNat 645564, Int.ofNat 76050, Int.ofNat 124846, Int.ofNat 35250, Int.negSucc 76385, Int.negSucc 1396,
    Int.negSucc 2156, Int.negSucc 3876, Int.ofNat 4096, Int.negSucc 499, Int.ofNat 199, Int.ofNat 188, Int.negSucc 105, Int.ofNat 50,
    Int.negSucc 17, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 99400977677402, Int.negSucc 209635243479412, Int.ofNat 233665045802661, Int.negSucc 247398440381378, Int.ofNat 223543521248324, Int.negSucc 152841949784658, Int.ofNat 57832100318700, Int.ofNat 20862336640661,
    Int.negSucc 55930344319100, Int.ofNat 51054162675972, Int.negSucc 29725870982166, Int.ofNat 12065482685386, Int.negSucc 3738846306217, Int.ofNat 1161373329838, Int.negSucc 340552298425, Int.negSucc 67420143354,
    Int.ofNat 166206046822, Int.negSucc 86050695493, Int.negSucc 143349217, Int.ofNat 44210767048, Int.negSucc 46083707531, Int.ofNat 11358664272, Int.ofNat 20503794579, Int.negSucc 20037524918,
    Int.ofNat 100678397, Int.ofNat 8858942892, Int.negSucc 3733263567, Int.negSucc 1332453298, Int.ofNat 1961737315, Int.ofNat 32243942, Int.negSucc 321289317, Int.negSucc 55540629,
    Int.negSucc 105412272, Int.negSucc 251298801, Int.negSucc 197609421, Int.ofNat 242698975, Int.ofNat 284206306, Int.negSucc 53844670, Int.negSucc 85373072, Int.ofNat 34780351,
    Int.negSucc 21054930, Int.negSucc 71292804, Int.ofNat 264462, Int.ofNat 44991118, Int.ofNat 15624131, Int.negSucc 7642153, Int.negSucc 6128326, Int.negSucc 2679126,
    Int.negSucc 42549, Int.ofNat 946385, Int.ofNat 54294, Int.ofNat 153788, Int.ofNat 184644, Int.negSucc 118789, Int.negSucc 19151, Int.ofNat 8364,
    Int.negSucc 17505, Int.ofNat 8853, Int.negSucc 136, Int.negSucc 684, Int.ofNat 1030, Int.negSucc 477, Int.ofNat 188, Int.negSucc 54,
    Int.ofNat 12, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p3 : List (List Int) := [
  [
    Int.negSucc 57157541110829, Int.ofNat 125101284165844, Int.negSucc 132476955165713, Int.ofNat 92724515533380, Int.ofNat 251649583849, Int.negSucc 99731202846330, Int.ofNat 148368951544660, Int.negSucc 128993879845401,
    Int.ofNat 71939999439573, Int.negSucc 20234709106297, Int.negSucc 4917448671555, Int.ofNat 8575634173300, Int.negSucc 4747720789604, Int.ofNat 1757770089514, Int.negSucc 696993707368, Int.ofNat 329216812785,
    Int.negSucc 73033823968, Int.negSucc 58879626213, Int.ofNat 70539693522, Int.negSucc 32696026217, Int.negSucc 12222847976, Int.ofNat 32073020803, Int.negSucc 17055900782, Int.negSucc 8236208821,
    Int.ofNat 13251827517, Int.negSucc 2430577294, Int.negSucc 4089664726, Int.ofNat 2847115247, Int.ofNat 526567519, Int.negSucc 647384705, Int.ofNat 46788152, Int.negSucc 243259203,
    Int.negSucc 105149998, Int.negSucc 138191086, Int.negSucc 99500130, Int.ofNat 336632972, Int.ofNat 202494356, Int.negSucc 157811341, Int.negSucc 57499598, Int.ofNat 51599388,
    Int.negSucc 51809513, Int.negSucc 54036778, Int.ofNat 31766011, Int.ofNat 38454571, Int.ofNat 3439540, Int.negSucc 10009616, Int.negSucc 6714290, Int.negSucc 62520,
    Int.ofNat 1329405, Int.negSucc 190185, Int.ofNat 275033, Int.ofNat 345810, Int.negSucc 147748, Int.negSucc 17665, Int.ofNat 4322, Int.negSucc 31586,
    Int.ofNat 13227, Int.ofNat 147, Int.negSucc 1270, Int.ofNat 1769, Int.negSucc 698, Int.ofNat 231, Int.negSucc 40, Int.negSucc 1,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 43533466091507, Int.ofNat 90387837913718, Int.negSucc 105695147207796, Int.ofNat 135711136554987, Int.negSucc 162455121155731, Int.ofNat 156783409077732, Int.negSucc 108794579510347, Int.ofNat 41248804739866,
    Int.ofNat 10973101964290, Int.negSucc 30602484270136, Int.ofNat 25575619124017, Int.negSucc 13476569152848, Int.ofNat 5115522179348, Int.negSucc 1645686110527, Int.ofNat 519746148644, Int.negSucc 73993303468,
    Int.negSucc 88153253209, Int.ofNat 70378465607, Int.negSucc 5253098390, Int.negSucc 35133809484, Int.ofNat 34629219326, Int.negSucc 6983230609, Int.negSucc 17208122723, Int.ofNat 14556708896,
    Int.ofNat 1493201126, Int.negSucc 7262960434, Int.ofNat 2712010448, Int.ofNat 2026142711, Int.negSucc 1299417361, Int.negSucc 49850118, Int.negSucc 52499750, Int.negSucc 233469297,
    Int.ofNat 38966333, Int.negSucc 256206187, Int.ofNat 107560131, Int.ofNat 461220104, Int.negSucc 38378517, Int.negSucc 227618464, Int.ofNat 46660263, Int.ofNat 39435690,
    Int.negSucc 84267332, Int.negSucc 21636038, Int.ofNat 52463666, Int.ofNat 28214346, Int.negSucc 10080321, Int.negSucc 12777880, Int.negSucc 1469204, Int.ofNat 1723499,
    Int.ofNat 1542, Int.ofNat 147120, Int.ofNat 456120, Int.negSucc 18149, Int.negSucc 67778, Int.ofNat 6489, Int.negSucc 36777, Int.ofNat 1172,
    Int.ofNat 8720, Int.negSucc 3963, Int.ofNat 2231, Int.negSucc 32, Int.negSucc 312, Int.ofNat 252, Int.negSucc 117, Int.ofNat 40,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 69361190559008, Int.negSucc 153544911143267, Int.ofNat 174309758911369, Int.negSucc 155951024268819, Int.ofNat 81785335142423, Int.ofNat 16216685191310, Int.negSucc 85828130269600, Int.ofNat 99218733284753,
    Int.negSucc 69510783020908, Int.ofNat 30133671504393, Int.negSucc 4850317136101, Int.negSucc 3309647269969, Int.ofNat 2830824660787, Int.negSucc 1127663355995, Int.ofNat 414077198960, Int.negSucc 221289021502,
    Int.ofNat 76515946831, Int.ofNat 28448323375, Int.negSucc 51978829328, Int.ofNat 25241698752, Int.ofNat 8474484829, Int.negSucc 23493584144, Int.ofNat 11770444906, Int.ofNat 6390073460,
    Int.negSucc 8997416105, Int.ofNat 1234414607, Int.ofNat 3692148568, Int.negSucc 1379494037, Int.negSucc 741722332, Int.ofNat 353453516, Int.negSucc 247909510, Int.negSucc 50125226,
    Int.negSucc 138598239, Int.negSucc 143965959, Int.ofNat 465901312, Int.ofNat 246128547, Int.negSucc 302479810, Int.negSucc 98196367, Int.ofNat 130064208, Int.negSucc 35920138,
    Int.negSucc 91756337, Int.ofNat 30069538, Int.ofNat 60355004, Int.ofNat 3565753, Int.negSucc 20129834, Int.negSucc 6521061, Int.ofNat 2543173, Int.ofNat 684627,
    Int.negSucc 310192, Int.ofNat 615690, Int.ofNat 159835, Int.negSucc 134980, Int.ofNat 48063, Int.negSucc 58735, Int.negSucc 19639, Int.ofNat 24102,
    Int.negSucc 9745, Int.ofNat 3367, Int.ofNat 1088, Int.negSucc 1227, Int.ofNat 715, Int.negSucc 272, Int.ofNat 74, Int.negSucc 12,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 14307502540827, Int.ofNat 39775321876671, Int.negSucc 45195705035135, Int.negSucc 24872721270, Int.ofNat 91535520553025, Int.negSucc 168752479042161, Int.ofNat 175381304484794, Int.negSucc 113536816175969,
    Int.ofNat 33681070757857, Int.ofNat 17282312248416, Int.negSucc 29316221945626, Int.ofNat 20152578333150, Int.negSucc 8950720632186, Int.ofNat 2941741072781, Int.negSucc 870983171271, Int.ofNat 234400817001,
    Int.ofNat 5238507913, Int.negSucc 54466720346, Int.ofNat 14992464134, Int.ofNat 22370854642, Int.negSucc 27266520064, Int.ofNat 7154212588, Int.ofNat 11707887231, Int.negSucc 10521320062,
    Int.negSucc 251062452, Int.ofNat 5044808556, Int.negSucc 1136633968, Int.negSucc 1490815573, Int.ofNat 453045876, Int.ofNat 129231313, Int.negSucc 319257393, Int.negSucc 117966648,
    Int.negSucc 91090225, Int.ofNat 256006311, Int.ofNat 414819979, Int.negSucc 142845928, Int.negSucc 280275628, Int.ofNat 94124007, Int.ofNat 82430805, Int.negSucc 114150728,
    Int.negSucc 37797874, Int.ofNat 75603286, Int.ofNat 35225763, Int.negSucc 20787307, Int.negSucc 16330918, Int.ofNat 1084263, Int.ofNat 2693940, Int.negSucc 436170,
    Int.ofNat 211464, Int.ofNat 515641, Int.negSucc 119500, Int.ofNat 4429, Int.negSucc 13480, Int.negSucc 66793, Int.ofNat 26978, Int.ofNat 1281,
    Int.negSucc 4917, Int.ofNat 5164, Int.negSucc 1815, Int.ofNat 227, Int.ofNat 245, Int.negSucc 212, Int.ofNat 102, Int.negSucc 36,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 34993779540785, Int.ofNat 72610469121860, Int.negSucc 86347952332560, Int.ofNat 114090834575656, Int.negSucc 136558720258829, Int.ofNat 124298411402354, Int.negSucc 70733180785866, Int.ofNat 3402638049582,
    Int.ofNat 41528644673918, Int.negSucc 50358529642160, Int.ofNat 35804653214245, Int.negSucc 17719268423245, Int.ofNat 6447712330566, Int.negSucc 1850653609186, Int.ofNat 448328688327, Int.negSucc 54008715214,
    Int.negSucc 28343102057, Int.ofNat 1490859072, Int.ofNat 25346945860, Int.negSucc 21119059472, Int.negSucc 328589104, Int.ofNat 15567526420, Int.negSucc 11019109930, Int.negSucc 1436669073,
    Int.ofNat 6480171922, Int.negSucc 1841369479, Int.negSucc 1437116684, Int.ofNat 440381750, Int.ofNat 128429896, Int.negSucc 150573852, Int.negSucc 322976116, Int.negSucc 28321713,
    Int.ofNat 216448292, Int.ofNat 356809058, Int.ofNat 73782942, Int.negSucc 321666376, Int.negSucc 66260302, Int.ofNat 169899593, Int.negSucc 46642596, Int.negSucc 114180483,
    Int.ofNat 44110608, Int.ofNat 76711520, Int.negSucc 2748327, Int.negSucc 31337279, Int.negSucc 4733570, Int.ofNat 6812328, Int.negSucc 913745, Int.negSucc 393806,
    Int.ofNat 1367941, Int.negSucc 522329, Int.ofNat 44603, Int.ofNat 211434, Int.negSucc 268156, Int.ofNat 64509, Int.ofNat 33811, Int.negSucc 39754,
    Int.ofNat 22906, Int.negSucc 5181, Int.negSucc 1472, Int.ofNat 2247, Int.negSucc 1301, Int.ofNat 510, Int.negSucc 144, Int.ofNat 26,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26215392278414, Int.negSucc 63387172774507, Int.ofNat 80923607486396, Int.negSucc 74796481373147, Int.ofNat 31258831217084, Int.ofNat 31409893123448, Int.negSucc 78288094511787, Int.ofNat 87540164371387,
    Int.negSucc 65088545337304, Int.ofNat 33462314356053, Int.negSucc 10835666945947, Int.ofNat 1158005450036, Int.ofNat 795441660603, Int.negSucc 529498107203, Int.ofNat 241632656010, Int.negSucc 108129394690,
    Int.ofNat 14997306835, Int.ofNat 23405364757, Int.negSucc 11648029372, Int.negSucc 10018453863, Int.ofNat 17478464923, Int.negSucc 7539058624, Int.negSucc 5212542299, Int.ofNat 8697480026,
    Int.negSucc 2520280947, Int.negSucc 1944751269, Int.ofNat 1307466804, Int.negSucc 631245835, Int.ofNat 275374421, Int.negSucc 240985164, Int.negSucc 457531151, Int.ofNat 521479108,
    Int.ofNat 325081647, Int.negSucc 28052441, Int.negSucc 138320684, Int.negSucc 145962439, Int.ofNat 70086078, Int.ofNat 60623934, Int.negSucc 102217831, Int.negSucc 35807807,
    Int.ofNat 88282784, Int.ofNat 39122634, Int.negSucc 37712541, Int.negSucc 16911429, Int.ofNat 7801021, Int.negSucc 350976, Int.ofNat 596999, Int.ofNat 1577770,
    Int.negSucc 1490202, Int.ofNat 577712, Int.ofNat 435700, Int.negSucc 609203, Int.ofNat 173876, Int.ofNat 56756, Int.negSucc 89576, Int.ofNat 52431,
    Int.negSucc 11337, Int.negSucc 4345, Int.ofNat 5614, Int.negSucc 2929, Int.ofNat 936, Int.negSucc 140, Int.negSucc 41, Int.ofNat 41,
    Int.negSucc 18, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10793751038944, Int.negSucc 14923424292136, Int.ofNat 9702283740782, Int.negSucc 29669348039650, Int.ofNat 72865067580782, Int.negSucc 107920594522171, Int.ofNat 105824664692362, Int.negSucc 68366692564407,
    Int.ofNat 22639780722102, Int.ofNat 6547504195090, Int.negSucc 14222959430175, Int.ofNat 10128244247357, Int.negSucc 4597076261992, Int.ofNat 1555461771207, Int.negSucc 465289284955, Int.ofNat 118693974461,
    Int.negSucc 4164447057, Int.negSucc 8018039336, Int.negSucc 8429581412, Int.ofNat 12856459060, Int.negSucc 1661744296, Int.negSucc 9025447676, Int.ofNat 9610216003, Int.negSucc 1363876457,
    Int.negSucc 4334512209, Int.ofNat 3273016040, Int.negSucc 1150656027, Int.negSucc 360048987, Int.ofNat 770548915, Int.negSucc 1159843487, Int.ofNat 551477902, Int.ofNat 772627565,
    Int.negSucc 451760304, Int.negSucc 15897994, Int.ofNat 76071071, Int.negSucc 200880040, Int.ofNat 61515459, Int.ofNat 67742570, Int.negSucc 112550193, Int.ofNat 16891308,
    Int.ofNat 96404552, Int.negSucc 11840410, Int.negSucc 38150484, Int.negSucc 974056, Int.ofNat 3637672, Int.ofNat 3817779, Int.ofNat 778180, Int.negSucc 2915999,
    Int.ofNat 1324379, Int.ofNat 838433, Int.negSucc 1040315, Int.ofNat 240310, Int.ofNat 137750, Int.negSucc 169893, Int.ofNat 82904, Int.negSucc 5433,
    Int.negSucc 17485, Int.ofNat 13434, Int.negSucc 5057, Int.ofNat 564, Int.ofNat 606, Int.negSucc 509, Int.ofNat 243, Int.negSucc 86,
    Int.ofNat 25, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 22730335956917, Int.ofNat 47487711475618, Int.negSucc 54199040528713, Int.ofNat 63347146680840, Int.negSucc 65691512251193, Int.ofNat 51644085476220, Int.negSucc 22844032502159, Int.negSucc 6825640664786,
    Int.ofNat 23335777848985, Int.negSucc 23815067612730, Int.ofNat 15623333720431, Int.negSucc 7329611999199, Int.ofNat 2568004189531, Int.negSucc 710849607690, Int.ofNat 155327652417, Int.negSucc 11089010278,
    Int.negSucc 6775026712, Int.negSucc 3148275527, Int.ofNat 4124165737, Int.ofNat 4253896351, Int.negSucc 8754618128, Int.ofNat 5530861700, Int.ofNat 2459619347, Int.negSucc 6624996543,
    Int.ofNat 3737276770, Int.ofNat 98793276, Int.negSucc 2257484369, Int.ofNat 1982354000, Int.negSucc 1146721498, Int.negSucc 288597355, Int.ofNat 1653320449, Int.negSucc 718010088,
    Int.negSucc 367459894, Int.ofNat 609572990, Int.negSucc 395994377, Int.negSucc 211716965, Int.ofNat 358738015, Int.negSucc 75662100, Int.negSucc 167208360, Int.ofNat 128078914,
    Int.ofNat 70079164, Int.negSucc 57526060, Int.negSucc 29947242, Int.ofNat 8339048, Int.ofNat 13484315, Int.negSucc 651929, Int.negSucc 6509493, Int.ofNat 2717702,
    Int.ofNat 1796182, Int.negSucc 1894436, Int.ofNat 365458, Int.ofNat 313423, Int.negSucc 346561, Int.ofNat 151195, Int.ofNat 6915, Int.negSucc 47693,
    Int.ofNat 31842, Int.negSucc 10138, Int.negSucc 306, Int.ofNat 2355, Int.negSucc 1575, Int.ofNat 680, Int.negSucc 221, Int.ofNat 55,
    Int.negSucc 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p4 : List (List Int) := [
  [
    Int.ofNat 69106715175, Int.negSucc 3345665347547, Int.ofNat 8292672917544, Int.negSucc 6025456113463, Int.negSucc 6831122190270, Int.ofNat 23781518738558, Int.negSucc 34130580611239, Int.ofNat 32413598210754,
    Int.negSucc 22027689779531, Int.ofNat 10595384648562, Int.negSucc 3243181981487, Int.ofNat 322308005564, Int.ofNat 256967499377, Int.negSucc 207038366443, Int.ofNat 116883717660, Int.negSucc 45012016196,
    Int.ofNat 2168116495, Int.ofNat 5101670880, Int.ofNat 3431877870, Int.negSucc 5540308239, Int.ofNat 291731131, Int.ofNat 5704322811, Int.negSucc 6394987521, Int.ofNat 1193515260,
    Int.ofNat 2980083794, Int.negSucc 3871381958, Int.ofNat 1684233047, Int.ofNat 357817172, Int.negSucc 1595565809, Int.ofNat 2057125033, Int.negSucc 223052896, Int.negSucc 1164060705,
    Int.ofNat 1023102118, Int.negSucc 211032532, Int.negSucc 703917844, Int.ofNat 584213126, Int.ofNat 147252041, Int.negSucc 417975241, Int.ofNat 79838039, Int.ofNat 214114511,
    Int.negSucc 54699982, Int.negSucc 90274272, Int.ofNat 10317455, Int.ofNat 34887402, Int.negSucc 3810538, Int.negSucc 13058580, Int.ofNat 5426865, Int.ofNat 2871998,
    Int.negSucc 2998539, Int.ofNat 665137, Int.ofNat 397398, Int.negSucc 528937, Int.ofNat 255431, Int.ofNat 331, Int.negSucc 75876, Int.ofNat 52387,
    Int.negSucc 15766, Int.negSucc 1694, Int.ofNat 4468, Int.negSucc 2632, Int.ofNat 963, Int.negSucc 226, Int.ofNat 18, Int.ofNat 12,
    Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 23079057573908, Int.negSucc 49919507327704, Int.ofNat 55391299271879, Int.negSucc 51601844869605, Int.ofNat 34487414602873, Int.negSucc 11384008606463, Int.negSucc 5974851702386, Int.ofNat 11497625468739,
    Int.negSucc 7920878677129, Int.ofNat 2069644963440, Int.ofNat 1344421116885, Int.negSucc 1792341607073, Int.ofNat 975690329460, Int.negSucc 298607759004, Int.ofNat 66566424021, Int.negSucc 35099935163,
    Int.ofNat 20457512761, Int.negSucc 638084858, Int.negSucc 4332460241, Int.negSucc 1132334717, Int.ofNat 5206959406, Int.negSucc 3532308334, Int.negSucc 2278105204, Int.ofNat 4841232255,
    Int.negSucc 3328660630, Int.negSucc 443925010, Int.ofNat 2470465134, Int.negSucc 2126776649, Int.ofNat 1189606836, Int.ofNat 965857515, Int.negSucc 1810223706, Int.ofNat 797049101,
    Int.ofNat 425193616, Int.negSucc 1111271173, Int.ofNat 492784907, Int.ofNat 520222620, Int.negSucc 592689000, Int.negSucc 89930264, Int.ofNat 379846589, Int.negSucc 1401078,
    Int.negSucc 177682779, Int.negSucc 420125, Int.ofNat 68767768, Int.negSucc 5503581, Int.negSucc 22980739, Int.ofNat 8035402, Int.ofNat 4558862, Int.negSucc 3887268,
    Int.ofNat 740969, Int.ofNat 432741, Int.negSucc 618654, Int.ofNat 320651, Int.ofNat 450, Int.negSucc 101207, Int.ofNat 66944, Int.negSucc 15071,
    Int.negSucc 7088, Int.ofNat 7900, Int.negSucc 3524, Int.ofNat 732, Int.ofNat 146, Int.negSucc 206, Int.ofNat 108, Int.negSucc 40,
    Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 19192596571086, Int.ofNat 46445089114215, Int.negSucc 54572528100263, Int.ofNat 35792372811020, Int.ofNat 11421309758315, Int.negSucc 57197750112069, Int.ofNat 70593301776839, Int.negSucc 48807772682492,
    Int.ofNat 14597986927307, Int.ofNat 8660695522729, Int.negSucc 14439514934256, Int.ofNat 10084636906455, Int.negSucc 4538614473880, Int.ofNat 1474741227431, Int.negSucc 420796777368, Int.ofNat 129419980143,
    Int.negSucc 23574567361, Int.negSucc 9994825060, Int.ofNat 5483944665, Int.ofNat 2495941054, Int.negSucc 2419954179, Int.negSucc 2888042128, Int.ofNat 4331518296, Int.negSucc 1315099436,
    Int.negSucc 2713193664, Int.ofNat 3556679607, Int.negSucc 1159346224, Int.negSucc 670704070, Int.ofNat 1986846944, Int.negSucc 1591526957, Int.negSucc 148423620, Int.ofNat 1141154328,
    Int.negSucc 1057845600, Int.ofNat 2154529, Int.ofNat 858166357, Int.negSucc 525543771, Int.negSucc 364040882, Int.ofNat 481209000, Int.ofNat 127647293, Int.negSucc 268728265,
    Int.negSucc 40924754, Int.ofNat 113012895, Int.ofNat 496995, Int.negSucc 37323201, Int.ofNat 8968968, Int.ofNat 7357747, Int.negSucc 4158208, Int.ofNat 444827,
    Int.ofNat 240300, Int.negSucc 487016, Int.ofNat 374056, Int.negSucc 69195, Int.negSucc 82208, Int.ofNat 74298, Int.negSucc 21796, Int.negSucc 5330,
    Int.ofNat 8014, Int.negSucc 3723, Int.ofNat 772, Int.ofNat 159, Int.negSucc 221, Int.ofNat 118, Int.negSucc 47, Int.ofNat 16,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3288248063386, Int.ofNat 4668646746944, Int.negSucc 7905941597777, Int.ofNat 28214154299594, Int.negSucc 57552923338744, Int.ofNat 71024410868435, Int.negSucc 53596210539589, Int.ofNat 16470276281849,
    Int.ofNat 15476454852416, Int.negSucc 27269265009185, Int.ofNat 22223722960049, Int.negSucc 12047309143738, Int.ofNat 4704480304687, Int.negSucc 1421600634641, Int.ofNat 380527825512, Int.negSucc 85214097501,
    Int.negSucc 2452515627, Int.ofNat 11563543624, Int.negSucc 1250781169, Int.negSucc 3121931290, Int.negSucc 79686607, Int.ofNat 1877934823, Int.ofNat 66434233, Int.negSucc 2836896482,
    Int.ofNat 2788147665, Int.ofNat 414763443, Int.negSucc 2103854600, Int.ofNat 2008344775, Int.negSucc 529184493, Int.negSucc 1230702278, Int.ofNat 1410651887, Int.negSucc 461772531,
    Int.negSucc 671366344, Int.ofNat 948461841, Int.negSucc 162719539, Int.negSucc 659984720, Int.ofNat 434693366, Int.ofNat 335802491, Int.negSucc 326984536, Int.negSucc 128121646,
    Int.ofNat 159368374, Int.ofNat 23769304, Int.negSucc 55314572, Int.ofNat 3853687, Int.ofNat 12020804, Int.negSucc 1900467, Int.negSucc 1391906, Int.negSucc 500507,
    Int.ofNat 581592, Int.ofNat 99653, Int.negSucc 288217, Int.ofNat 161546, Int.negSucc 27627, Int.negSucc 23980, Int.ofNat 28494, Int.negSucc 17446,
    Int.ofNat 6213, Int.negSucc 85, Int.negSucc 1568, Int.ofNat 1217, Int.negSucc 571, Int.ofNat 184, Int.negSucc 36, Int.negSucc 0,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 17366101609712, Int.negSucc 44066118378531, Int.ofNat 60584550518840, Int.negSucc 61202805401957, Int.ofNat 34113299791282, Int.ofNat 9302338148200, Int.negSucc 44533301904523, Int.ofNat 54873880853388,
    Int.negSucc 42655539940883, Int.ofNat 22588194565434, Int.negSucc 7479346348960, Int.ofNat 794735496805, Int.ofNat 577507163003, Int.negSucc 358261761118, Int.ofNat 144571928739, Int.negSucc 73820521668,
    Int.ofNat 26974230685, Int.ofNat 2833682250, Int.negSucc 7652869121, Int.ofNat 1418406539, Int.ofNat 1718615210, Int.negSucc 187503775, Int.negSucc 1764202588, Int.ofNat 1411641423,
    Int.ofNat 1461274109, Int.negSucc 2318503842, Int.ofNat 1007834717, Int.ofNat 732643238, Int.negSucc 1700919671, Int.ofNat 944407198, Int.ofNat 384138226, Int.negSucc 1091050480,
    Int.ofNat 655611853, Int.ofNat 343782548, Int.negSucc 814065379, Int.ofNat 219177504, Int.ofNat 561912721, Int.negSucc 313940925, Int.negSucc 259206236, Int.ofNat 193194203,
    Int.ofNat 72490986, Int.negSucc 76308608, Int.negSucc 11629625, Int.ofNat 20889359, Int.ofNat 3487138, Int.negSucc 6107679, Int.negSucc 1239780, Int.ofNat 2763913,
    Int.negSucc 829402, Int.negSucc 502010, Int.ofNat 646751, Int.negSucc 304636, Int.ofNat 14554, Int.ofNat 92393, Int.negSucc 77277, Int.ofNat 31548,
    Int.negSucc 2443, Int.negSucc 6008, Int.ofNat 4807, Int.negSucc 2138, Int.ofNat 595, Int.negSucc 58, Int.negSucc 41, Int.ofNat 31,
    Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 10790997964745, Int.ofNat 34599217635323, Int.negSucc 49762589794497, Int.ofNat 26639363951163, Int.ofNat 37932430310733, Int.negSucc 100644019068679, Int.ofNat 116155953365734, Int.negSucc 80366559561329,
    Int.ofNat 26888278664920, Int.ofNat 9703361209621, Int.negSucc 19780159567517, Int.ofNat 14285073712066, Int.negSucc 6560652418614, Int.ofNat 2182991412141, Int.negSucc 629699859113, Int.ofNat 180992143909,
    Int.negSucc 26533423604, Int.negSucc 16057966313, Int.ofNat 8039547281, Int.ofNat 3315647758, Int.negSucc 3733592311, Int.ofNat 61363836, Int.ofNat 1542399202, Int.ofNat 632214486,
    Int.negSucc 1739859054, Int.ofNat 293426702, Int.ofNat 1314645248, Int.negSucc 1513780652, Int.ofNat 160766929, Int.ofNat 1036824417, Int.negSucc 1068410884, Int.ofNat 92232847,
    Int.ofNat 786951309, Int.negSucc 732170560, Int.negSucc 125884388, Int.ofNat 733059890, Int.negSucc 202473067, Int.negSucc 418952225, Int.ofNat 194929086, Int.ofNat 151637040,
    Int.negSucc 94520026, Int.negSucc 42439305, Int.ofNat 32983294, Int.ofNat 14808363, Int.negSucc 14018431, Int.negSucc 3422313, Int.ofNat 6898953, Int.negSucc 2124078,
    Int.negSucc 1302153, Int.ofNat 1647046, Int.negSucc 695740, Int.negSucc 70811, Int.ofNat 292398, Int.negSucc 192574, Int.ofNat 50441, Int.ofNat 18352,
    Int.negSucc 25898, Int.ofNat 13506, Int.negSucc 3571, Int.negSucc 282, Int.ofNat 842, Int.negSucc 512, Int.ofNat 210, Int.negSucc 66,
    Int.ofNat 17, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4003013636307, Int.ofNat 3986588039267, Int.negSucc 6085485509949, Int.ofNat 33984470567838, Int.negSucc 77499004944699, Int.ofNat 99948116042880, Int.negSucc 77687595892282, Int.ofNat 25462844376557,
    Int.ofNat 20851158532721, Int.negSucc 38754368188024, Int.ofNat 32164220961616, Int.negSucc 17684392994085, Int.ofNat 6982254336408, Int.negSucc 2103757828433, Int.ofNat 544696605692, Int.negSucc 121509069656,
    Int.ofNat 3932980846, Int.ofNat 11842873821, Int.negSucc 254214355, Int.negSucc 4729950557, Int.ofNat 2203298395, Int.ofNat 1271929294, Int.negSucc 1016995240, Int.negSucc 486004539,
    Int.ofNat 209905544, Int.ofNat 780149184, Int.negSucc 845774244, Int.negSucc 295549758, Int.ofNat 1062122344, Int.negSucc 688025341, Int.negSucc 372098233, Int.ofNat 922725932,
    Int.negSucc 471387013, Int.negSucc 415760819, Int.ofNat 779057912, Int.negSucc 52598008, Int.negSucc 555248329, Int.ofNat 169807914, Int.ofNat 246692829, Int.negSucc 107130934,
    Int.negSucc 91194407, Int.ofNat 50008066, Int.ofNat 36044122, Int.negSucc 29513151, Int.negSucc 7350377, Int.ofNat 15875412, Int.negSucc 5432271, Int.negSucc 3052798,
    Int.ofNat 4182908, Int.negSucc 1754188, Int.negSucc 316006, Int.ofNat 874863, Int.negSucc 527415, Int.ofNat 95125, Int.ofNat 92048, Int.negSucc 91974,
    Int.ofNat 40993, Int.negSucc 6865, Int.negSucc 4141, Int.ofNat 4234, Int.negSucc 2163, Int.ofNat 783, Int.negSucc 211, Int.ofNat 39,
    Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9696881528360, Int.negSucc 28329225735176, Int.ofNat 46781044688142, Int.negSucc 55840931654561, Int.ofNat 40920077613315, Int.negSucc 4715507813168, Int.negSucc 33686551561783, Int.ofNat 54132912589389,
    Int.negSucc 50828952363151, Int.ofNat 33507299526718, Int.negSucc 15943793860261, Int.ofNat 5339713273894, Int.negSucc 1170834135522, Int.ofNat 125646883224, Int.ofNat 39725507225, Int.negSucc 46702820203,
    Int.ofNat 19011675718, Int.ofNat 3305168759, Int.negSucc 5664063184, Int.ofNat 763298168, Int.ofNat 2088438739, Int.negSucc 1382329566, Int.negSucc 357645353, Int.ofNat 487711070,
    Int.ofNat 254295458, Int.negSucc 362813311, Int.negSucc 415505539, Int.ofNat 721797514, Int.negSucc 200037755, Int.negSucc 591129610, Int.ofNat 739350808, Int.negSucc 114129063,
    Int.negSucc 539795363, Int.ofNat 636608457, Int.ofNat 91560511, Int.negSucc 588046801, Int.ofNat 108152756, Int.ofNat 320239585, Int.negSucc 99051993, Int.negSucc 149072087,
    Int.ofNat 66435379, Int.ofNat 65689527, Int.negSucc 51833674, Int.negSucc 11788083, Int.ofNat 29041437, Int.negSucc 11374498, Int.negSucc 4952554, Int.ofNat 8068751,
    Int.negSucc 3749478, Int.negSucc 466727, Int.ofNat 1782810, Int.negSucc 1130535, Int.ofNat 207931, Int.ofNat 208985, Int.negSucc 208017, Int.ofNat 89478,
    Int.negSucc 11045, Int.negSucc 12412, Int.ofNat 10675, Int.negSucc 4882, Int.ofNat 1466, Int.negSucc 237, Int.negSucc 34, Int.ofNat 43,
    Int.negSucc 19, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p5 : List (List Int) := [
  [
    Int.negSucc 3187823193328, Int.ofNat 19358437791422, Int.negSucc 36922529546956, Int.ofNat 21892176809924, Int.ofNat 31410352926088, Int.negSucc 87130751316650, Int.ofNat 104723714833875, Int.negSucc 77406332941835,
    Int.ofNat 31913535656822, Int.ofNat 1676767132626, Int.negSucc 13245065980618, Int.ofNat 10709812895585, Int.negSucc 5177917289640, Int.ofNat 1797328107469, Int.negSucc 539945245830, Int.ofNat 157377303493,
    Int.negSucc 22112764579, Int.negSucc 12964700015, Int.ofNat 5337704671, Int.ofNat 3660468023, Int.negSucc 3430687238, Int.negSucc 345751931, Int.ofNat 1686499929, Int.negSucc 482654413,
    Int.negSucc 549905080, Int.ofNat 59788347, Int.ofNat 405397187, Int.negSucc 76347282, Int.negSucc 513269595, Int.ofNat 518773025, Int.ofNat 104130349, Int.negSucc 516548925,
    Int.ofNat 435964981, Int.ofNat 167908142, Int.negSucc 530804919, Int.ofNat 43679953, Int.ofNat 352679500, Int.negSucc 71712409, Int.negSucc 206159343, Int.ofNat 74426234,
    Int.ofNat 106371836, Int.negSucc 77603350, Int.negSucc 22309947, Int.ofNat 48297711, Int.negSucc 17601772, Int.negSucc 9695225, Int.ofNat 13876246, Int.negSucc 5772280,
    Int.negSucc 1429277, Int.ofNat 3296218, Int.negSucc 1840664, Int.ofNat 148662, Int.ofNat 499737, Int.negSucc 390667, Int.ofNat 126739, Int.ofNat 15185,
    Int.negSucc 40254, Int.ofNat 23402, Int.negSucc 7334, Int.ofNat 480, Int.ofNat 927, Int.negSucc 670, Int.ofNat 294, Int.negSucc 99,
    Int.ofNat 27, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5090683069683, Int.ofNat 5442743936119, Int.negSucc 4598820889627, Int.ofNat 27013208625666, Int.negSucc 65316017093834, Int.ofNat 87173907796208, Int.negSucc 70251152986379, Int.ofNat 25869062148733,
    Int.ofNat 14964617040128, Int.negSucc 31831342449747, Int.ofNat 27223886271044, Int.negSucc 15219520854804, Int.ofNat 6091092100762, Int.negSucc 1858886390619, Int.ofNat 486966234497, Int.negSucc 110625056418,
    Int.ofNat 5593767243, Int.ofNat 9477229455, Int.negSucc 612052301, Int.negSucc 3540281073, Int.ofNat 1110002170, Int.ofNat 1466522497, Int.negSucc 1267211172, Int.negSucc 285729010,
    Int.ofNat 571148677, Int.negSucc 58628528, Int.negSucc 76333727, Int.negSucc 205496909, Int.ofNat 298114763, Int.ofNat 118399430, Int.negSucc 366295657, Int.ofNat 272199389,
    Int.ofNat 108210997, Int.negSucc 382864452, Int.ofNat 38523373, Int.ofNat 287159768, Int.negSucc 35962643, Int.negSucc 223093191, Int.ofNat 63205070, Int.ofNat 149012584,
    Int.negSucc 102908312, Int.negSucc 39152079, Int.ofNat 76605866, Int.negSucc 26364791, Int.negSucc 18829619, Int.ofNat 24452347, Int.negSucc 8937358, Int.negSucc 3924431,
    Int.ofNat 6487788, Int.negSucc 3120383, Int.negSucc 196088, Int.ofNat 1230956, Int.negSucc 793439, Int.ofNat 173329, Int.ofNat 105411, Int.negSucc 117678,
    Int.ofNat 54799, Int.negSucc 10949, Int.negSucc 3906, Int.ofNat 4752, Int.negSucc 2544, Int.ofNat 962, Int.negSucc 279, Int.ofNat 61,
    Int.negSucc 9, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5530415331485, Int.negSucc 17772971974945, Int.ofNat 32439010216304, Int.negSucc 41792031253912, Int.ofNat 33794429591994, Int.negSucc 7925759726338, Int.negSucc 22725979971563, Int.ofNat 41583708691987,
    Int.negSucc 41731030669355, Int.ofNat 29186234781827, Int.negSucc 14878970254791, Int.ofNat 5501889313905, Int.negSucc 1433847204010, Int.ofNat 242831225877, Int.negSucc 531435213, Int.negSucc 28483847544,
    Int.ofNat 12496384723, Int.ofNat 1871815511, Int.negSucc 3310818287, Int.negSucc 66202871, Int.ofNat 1504240444, Int.negSucc 837868417, Int.negSucc 478794921, Int.ofNat 693581984,
    Int.negSucc 134370129, Int.negSucc 66636043, Int.negSucc 84541118, Int.ofNat 172134585, Int.ofNat 130943027, Int.negSucc 294881920, Int.ofNat 184057933, Int.ofNat 34358333,
    Int.negSucc 237149425, Int.ofNat 74829936, Int.ofNat 148933924, Int.ofNat 10516407, Int.negSucc 186608855, Int.ofNat 15424085, Int.ofNat 186792211, Int.negSucc 112130219,
    Int.negSucc 65010738, Int.ofNat 107613449, Int.negSucc 34102831, Int.negSucc 31053783, Int.ofNat 37842073, Int.negSucc 13021642, Int.negSucc 7194910, Int.ofNat 10877090,
    Int.negSucc 5014948, Int.negSucc 618446, Int.ofNat 2290293, Int.negSucc 1404976, Int.ofNat 247464, Int.ofNat 246474, Int.negSucc 237805, Int.ofNat 100214,
    Int.negSucc 12654, Int.negSucc 12928, Int.ofNat 11169, Int.negSucc 5133, Int.ofNat 1582, Int.negSucc 290, Int.negSucc 11, Int.ofNat 34,
    Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 284781088846, Int.ofNat 9504568568875, Int.negSucc 23977669084138, Int.ofNat 15144140494947, Int.ofNat 22157041390644, Int.negSucc 62594838719024, Int.ofNat 76489246030767, Int.negSucc 57925948738447,
    Int.ofNat 25441263220089, Int.negSucc 731257327193, Int.negSucc 8408162698632, Int.ofNat 7229391318093, Int.negSucc 3590413645685, Int.ofNat 1277301561435, Int.negSucc 393370324005, Int.ofNat 114544191483,
    Int.negSucc 15389519290, Int.negSucc 9287068516, Int.ofNat 3276425172, Int.ofNat 2621388360, Int.negSucc 1976372500, Int.negSucc 674294395, Int.ofNat 1447754600, Int.negSucc 368745031,
    Int.negSucc 363790983, Int.ofNat 209486564, Int.ofNat 116786072, Int.ofNat 69064670, Int.negSucc 311304658, Int.ofNat 213317309, Int.ofNat 7919261, Int.negSucc 219395338,
    Int.ofNat 181068533, Int.ofNat 15077390, Int.negSucc 2628486, Int.negSucc 86288925, Int.negSucc 44974398, Int.ofNat 197761475, Int.negSucc 96443466, Int.negSucc 100971309,
    Int.ofNat 137790805, Int.negSucc 33746120, Int.negSucc 51718376, Int.ofNat 53493268, Int.negSucc 13971873, Int.negSucc 13999741, Int.ofNat 16381322, Int.negSucc 6151082,
    Int.negSucc 2096732, Int.ofNat 3839951, Int.negSucc 1958932, Int.ofNat 78152, Int.ofNat 555498, Int.negSucc 399119, Int.ofNat 119520, Int.ofNat 19092,
    Int.negSucc 39943, Int.ofNat 22204, Int.negSucc 6706, Int.ofNat 357, Int.ofNat 880, Int.negSucc 617, Int.ofNat 269, Int.negSucc 90,
    Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4640208507783, Int.ofNat 5738277857368, Int.negSucc 4499040277619, Int.ofNat 19226331293606, Int.negSucc 44999024592923, Int.ofNat 59514501101257, Int.negSucc 47403770023694, Int.ofNat 16611002292189,
    Int.ofNat 11405271077167, Int.negSucc 22681585502719, Int.ofNat 19149432068864, Int.negSucc 10647482815118, Int.ofNat 4254169605355, Int.negSucc 1301398370039, Int.ofNat 341820046295, Int.negSucc 76881327522,
    Int.ofNat 3304662396, Int.ofNat 6711319371, Int.negSucc 577519679, Int.negSucc 2020167633, Int.ofNat 416718846, Int.ofNat 1193338668, Int.negSucc 750738613, Int.negSucc 315020584,
    Int.ofNat 593677577, Int.negSucc 212480219, Int.ofNat 66325531, Int.negSucc 197765950, Int.ofNat 137875997, Int.ofNat 65408232, Int.negSucc 264705843, Int.ofNat 275606022,
    Int.negSucc 70379803, Int.negSucc 75824441, Int.ofNat 76500010, Int.negSucc 112182801, Int.ofNat 154701533, Int.negSucc 36215876, Int.negSucc 139118981, Int.ofNat 153044376,
    Int.negSucc 22257625, Int.negSucc 79055085, Int.ofNat 71809069, Int.negSucc 12357706, Int.negSucc 25784917, Int.ofNat 24853756, Int.negSucc 6967037, Int.negSucc 5390520,
    Int.ofNat 6694924, Int.negSucc 2723796, Int.negSucc 480052, Int.ofNat 1247486, Int.negSucc 708225, Int.ofNat 118892, Int.ofNat 112587, Int.negSucc 106914,
    Int.ofNat 46074, Int.negSucc 7837, Int.negSucc 4059, Int.ofNat 4245, Int.negSucc 2188, Int.ofNat 813, Int.negSucc 234, Int.ofNat 52,
    Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3442408957832, Int.negSucc 11779700044962, Int.ofNat 22070997649744, Int.negSucc 27612889758228, Int.ofNat 20188679855584, Int.negSucc 774591031159, Int.negSucc 20352793544235, Int.ofNat 31804615412335,
    Int.negSucc 29944476415725, Int.ofNat 19990033182321, Int.negSucc 9726466024023, Int.ofNat 3384729455955, Int.negSucc 794325064943, Int.ofNat 99450406466, Int.ofNat 19734452086, Int.negSucc 24644691282,
    Int.ofNat 9110983795, Int.ofNat 1441050724, Int.negSucc 2003321333, Int.negSucc 203948671, Int.ofNat 945706584, Int.negSucc 196631145, Int.negSucc 635362707, Int.ofNat 702586663,
    Int.negSucc 253914791, Int.ofNat 5458432, Int.negSucc 46030633, Int.negSucc 47533402, Int.ofNat 235546657, Int.negSucc 325798645, Int.ofNat 243315103, Int.negSucc 8533230,
    Int.negSucc 190355187, Int.ofNat 207294814, Int.negSucc 137671753, Int.ofNat 68646284, Int.ofNat 53334906, Int.negSucc 171937176, Int.ofNat 142044628, Int.ofNat 7838710,
    Int.negSucc 108278227, Int.ofNat 83644705, Int.negSucc 4871759, Int.negSucc 39931999, Int.ofNat 33172012, Int.negSucc 6734517, Int.negSucc 9661043, Int.ofNat 10063626,
    Int.negSucc 3511944, Int.negSucc 1273981, Int.ofNat 2154947, Int.negSucc 1090225, Int.ofNat 90017, Int.ofNat 252337, Int.negSucc 197225, Int.ofNat 72121,
    Int.negSucc 3890, Int.negSucc 12545, Int.ofNat 9169, Int.negSucc 3899, Int.ofNat 1111, Int.negSucc 170, Int.negSucc 25, Int.ofNat 30,
    Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 825879528539, Int.ofNat 5186352958929, Int.negSucc 14813642292149, Int.ofNat 8252102224132, Int.ofNat 17580635907496, Int.negSucc 44759768333725, Int.ofNat 52962080616071, Int.negSucc 38848129321179,
    Int.ofNat 15869523420961, Int.ofNat 956875694749, Int.negSucc 6691739440340, Int.ofNat 5390121559548, Int.negSucc 2617377333360, Int.ofNat 921298776246, Int.negSucc 280186482951, Int.ofNat 79241750322,
    Int.negSucc 9683556532, Int.negSucc 6554096631, Int.ofNat 2329697854, Int.ofNat 1491902462, Int.negSucc 865315714, Int.negSucc 783234382, Int.ofNat 1043284743, Int.negSucc 188450875,
    Int.negSucc 420620494, Int.ofNat 327782558, Int.negSucc 174436585, Int.ofNat 240019778, Int.negSucc 271732881, Int.ofNat 112828564, Int.ofNat 144762247, Int.negSucc 312611296,
    Int.ofNat 263263405, Int.negSucc 76675492, Int.negSucc 69479305, Int.ofNat 143479296, Int.negSucc 166850880, Int.ofNat 93658887, Int.ofNat 51069260, Int.negSucc 131953251,
    Int.ofNat 83751855, Int.ofNat 12770579, Int.negSucc 57963280, Int.ofNat 38829399, Int.negSucc 1716274, Int.negSucc 16558041, Int.ofNat 13200393, Int.negSucc 2907723,
    Int.negSucc 3069391, Int.ofNat 3273546, Int.negSucc 1234505, Int.negSucc 211149, Int.ofNat 520169, Int.negSucc 292549, Int.ofNat 59316, Int.ofNat 32178,
    Int.negSucc 34888, Int.ofNat 16255, Int.negSucc 3855, Int.negSucc 429, Int.ofNat 931, Int.negSucc 541, Int.ofNat 218, Int.negSucc 69,
    Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3071586150667, Int.ofNat 4352400917091, Int.negSucc 4390779105164, Int.ofNat 13800324127854, Int.negSucc 28828064155889, Int.ofNat 35850928776725, Int.negSucc 26400842235110, Int.ofNat 6472668856444,
    Int.ofNat 10395776390886, Int.negSucc 16172955788020, Int.ofNat 12857616338629, Int.negSucc 6930488565797, Int.ofNat 2711929940176, Int.negSucc 815859766173, Int.ofNat 209693793434, Int.negSucc 44705678979,
    Int.ofNat 787821137, Int.ofNat 4275217528, Int.negSucc 354975347, Int.negSucc 1107572200, Int.ofNat 186357051, Int.ofNat 537355213, Int.negSucc 138926038, Int.negSucc 547299714,
    Int.ofNat 600954105, Int.negSucc 271978380, Int.ofNat 71874297, Int.negSucc 2883795, Int.negSucc 111650441, Int.ofNat 260054320, Int.negSucc 314317415, Int.ofNat 194996404,
    Int.ofNat 36962522, Int.negSucc 200024227, Int.ofNat 207292450, Int.negSucc 122119248, Int.ofNat 6148250, Int.ofNat 103516426, Int.negSucc 137199795, Int.ofNat 64752911,
    Int.ofNat 37241921, Int.negSucc 75107719, Int.ofNat 41375360, Int.ofNat 6829346, Int.negSucc 26054056, Int.ofNat 16885937, Int.negSucc 1200466, Int.negSucc 6218961,
    Int.ofNat 5023446, Int.negSucc 1273982, Int.negSucc 874796, Int.ofNat 1037127, Int.negSucc 448891, Int.ofNat 8123, Int.ofNat 116785, Int.negSucc 82601,
    Int.ofNat 29302, Int.negSucc 2038, Int.negSucc 4568, Int.ofNat 3535, Int.negSucc 1644, Int.ofNat 570, Int.negSucc 153, Int.ofNat 31,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p6 : List (List Int) := [
  [
    Int.ofNat 1793012538070, Int.negSucc 7317212828146, Int.ofNat 14558045547224, Int.negSucc 16927909925485, Int.ofNat 9147612203484, Int.ofNat 5959773010034, Int.negSucc 19672104122943, Int.ofNat 24699406269324,
    Int.negSucc 20534092919940, Int.ofNat 12238766291577, Int.negSucc 5177401299798, Int.ofNat 1421847378689, Int.negSucc 165598793744, Int.negSucc 52718847473, Int.ofNat 45981456654, Int.negSucc 24067435961,
    Int.ofNat 6460455512, Int.ofNat 1722563387, Int.negSucc 1676209089, Int.ofNat 5359091, Int.ofNat 307883914, Int.ofNat 225970720, Int.negSucc 638789504, Int.ofNat 451922178,
    Int.negSucc 10268203, Int.negSucc 202383583, Int.ofNat 217348600, Int.negSucc 244310819, Int.ofNat 269759314, Int.negSucc 192301071, Int.ofNat 17115604, Int.ofNat 174910646,
    Int.negSucc 261391117, Int.ofNat 185224274, Int.negSucc 33178910, Int.negSucc 86130979, Int.ofNat 139459214, Int.negSucc 117306842, Int.ofNat 26269120, Int.ofNat 65737064,
    Int.negSucc 84329245, Int.ofNat 34736901, Int.ofNat 19147068, Int.negSucc 34453908, Int.ofNat 18202011, Int.ofNat 1864173, Int.negSucc 9556440, Int.ofNat 6462580,
    Int.negSucc 994918, Int.negSucc 1703489, Int.ofNat 1577231, Int.negSucc 556963, Int.negSucc 95284, Int.ofNat 226382, Int.negSucc 131274, Int.ofNat 34420,
    Int.ofNat 6364, Int.negSucc 11516, Int.ofNat 6522, Int.negSucc 2330, Int.ofNat 505, Int.negSucc 2, Int.negSucc 56, Int.ofNat 31,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 456486182136, Int.ofNat 3312228168663, Int.negSucc 8767580563512, Int.ofNat 3163031156323, Int.ofNat 14700707804071, Int.negSucc 32123451934980, Int.ofNat 35751457861378, Int.negSucc 24458453727745,
    Int.ofNat 8240323308243, Int.ofNat 2741934649178, Int.negSucc 5779264893666, Int.ofNat 4199347982501, Int.negSucc 1951939362503, Int.ofNat 666419314216, Int.negSucc 195357916202, Int.ofNat 52503473467,
    Int.negSucc 5687858362, Int.negSucc 4568064343, Int.ofNat 1624377713, Int.ofNat 846558314, Int.negSucc 533237483, Int.negSucc 374431755, Int.ofNat 405461654, Int.ofNat 191325782,
    Int.negSucc 515290255, Int.ofNat 366906412, Int.negSucc 152576829, Int.ofNat 70264803, Int.ofNat 3748739, Int.negSucc 131337652, Int.ofNat 237437785, Int.negSucc 232448283,
    Int.ofNat 95389949, Int.ofNat 78280990, Int.negSucc 162407812, Int.ofNat 137766898, Int.negSucc 61239936, Int.negSucc 26296832, Int.ofNat 86695219, Int.negSucc 79574047,
    Int.ofNat 18124900, Int.ofNat 35328781, Int.negSucc 41506045, Int.ofNat 15429379, Int.ofNat 8347638, Int.negSucc 13772309, Int.ofNat 6884601, Int.ofNat 573129,
    Int.negSucc 3142744, Int.ofNat 2065008, Int.negSucc 370675, Int.negSucc 419063, Int.ofNat 405627, Int.negSucc 158670, Int.negSucc 621, Int.ofNat 40294,
    Int.negSucc 27222, Int.ofNat 9658, Int.negSucc 1007, Int.negSucc 1144, Int.ofNat 953, Int.negSucc 459, Int.ofNat 167, Int.negSucc 50,
    Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1347575576346, Int.ofNat 2261537074496, Int.negSucc 3595429295655, Int.ofNat 9909140247830, Int.negSucc 18078285256578, Int.ofNat 20279981198350, Int.negSucc 12709916308266, Int.ofNat 71949522313,
    Int.ofNat 9398669685773, Int.negSucc 11608527088697, Int.ofNat 8543552351150, Int.negSucc 4402074865234, Int.ofNat 1663340638317, Int.negSucc 482746468418, Int.ofNat 117783451685, Int.negSucc 22935204692,
    Int.negSucc 191371444, Int.ofNat 2066096863, Int.ofNat 146559420, Int.negSucc 833154642, Int.ofNat 332282508, Int.ofNat 39294845, Int.ofNat 150000437, Int.negSucc 400679864,
    Int.ofNat 285980596, Int.negSucc 1550765, Int.negSucc 154431164, Int.ofNat 188956552, Int.negSucc 195832367, Int.ofNat 177487215, Int.negSucc 103358137, Int.negSucc 26053282,
    Int.ofNat 149902474, Int.negSucc 178293894, Int.ofNat 99057174, Int.ofNat 8394590, Int.negSucc 77827892, Int.ofNat 93206147, Int.negSucc 56657386, Int.negSucc 6948180,
    Int.ofNat 49116076, Int.negSucc 43086569, Int.ofNat 9208286, Int.ofNat 16074437, Int.negSucc 18070469, Int.ofNat 6742419, Int.ofNat 2961066, Int.negSucc 5182247,
    Int.ofNat 2697120, Int.negSucc 7512, Int.negSucc 967974, Int.ofNat 700367, Int.negSucc 193420, Int.negSucc 70357, Int.ofNat 103347, Int.negSucc 54837,
    Int.ofNat 13907, Int.ofNat 2377, Int.negSucc 4518, Int.ofNat 2715, Int.negSucc 1113, Int.ofNat 346, Int.negSucc 81, Int.ofNat 12,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 768456438310, Int.negSucc 4382090740132, Int.ofNat 9477031957266, Int.negSucc 9990969931187, Int.ofNat 2631457837183, Int.ofNat 8966082235033, Int.negSucc 17578330069544, Int.ofNat 18720364299780,
    Int.negSucc 13648256749073, Int.ofNat 6948213606117, Int.negSucc 2230602783591, Int.ofNat 212450511113, Int.ofNat 200078620631, Int.negSucc 134302993945, Int.ofNat 57124264650, Int.negSucc 21730133125,
    Int.ofNat 4309745057, Int.ofNat 1865627662, Int.negSucc 1336696028, Int.negSucc 20906021, Int.ofNat 226888652, Int.ofNat 112885425, Int.negSucc 267488423, Int.ofNat 46465750,
    Int.ofNat 232700217, Int.negSucc 282386765, Int.ofNat 190066957, Int.negSucc 114598903, Int.ofNat 52634823, Int.ofNat 33241964, Int.negSucc 120579262, Int.ofNat 165262518,
    Int.negSucc 129305042, Int.ofNat 24173753, Int.ofNat 72397787, Int.negSucc 102030509, Int.ofNat 74728313, Int.negSucc 21114371, Int.negSucc 32514840, Int.ofNat 55611178,
    Int.negSucc 35841987, Int.negSucc 1923866, Int.ofNat 23404302, Int.negSucc 19301163, Int.ofNat 4152156, Int.ofNat 5964570, Int.negSucc 6688027, Int.ofNat 2663703,
    Int.ofNat 690875, Int.negSucc 1548548, Int.ofNat 898661, Int.negSucc 133345, Int.negSucc 186469, Int.ofNat 171778, Int.negSucc 70738, Int.ofNat 6536,
    Int.ofNat 11729, Int.negSucc 9401, Int.ofNat 4095, Int.negSucc 1084, Int.ofNat 65, Int.ofNat 107, Int.negSucc 72, Int.ofNat 30,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 358412458017, Int.ofNat 1693903507799, Int.negSucc 4388010706433, Int.negSucc 122095613791, Int.ofNat 11911670760023, Int.negSucc 22344551715801, Int.ofNat 23126197541756, Int.negSucc 14426774902374,
    Int.ofNat 3401836695735, Int.ofNat 3390416308514, Int.negSucc 4700423487928, Int.ofNat 3137595493782, Int.negSucc 1398760848090, Int.ofNat 462771746266, Int.negSucc 130512069614, Int.ofNat 33277861830,
    Int.negSucc 3283557035, Int.negSucc 2731195429, Int.ofNat 775788545, Int.ofNat 726247712, Int.negSucc 520448670, Int.negSucc 30805307, Int.ofNat 71894126, Int.ofNat 214600809,
    Int.negSucc 301772283, Int.ofNat 121498582, Int.ofNat 52100824, Int.negSucc 106597261, Int.ofNat 115426047, Int.negSucc 121938391, Int.ofNat 106273775, Int.negSucc 47257011,
    Int.negSucc 43652610, Int.ofNat 108464189, Int.negSucc 98319138, Int.ofNat 36617847, Int.ofNat 21905864, Int.negSucc 51900838, Int.ofNat 49873216, Int.negSucc 20339864,
    Int.negSucc 14863916, Int.ofNat 29004938, Int.negSucc 17751893, Int.negSucc 950270, Int.ofNat 10181371, Int.negSucc 7863378, Int.ofNat 1544780, Int.ofNat 2246337,
    Int.negSucc 2364083, Int.ofNat 903581, Int.ofNat 198443, Int.negSucc 456602, Int.ofNat 266553, Int.negSucc 53819, Int.negSucc 36456, Int.ofNat 39916,
    Int.negSucc 19328, Int.ofNat 4590, Int.ofNat 831, Int.negSucc 1477, Int.ofNat 885, Int.negSucc 373, Int.ofNat 125, Int.negSucc 34,
    Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 260547889799, Int.ofNat 906367066554, Int.negSucc 2894370244610, Int.ofNat 6944648793057, Int.negSucc 10509262982812, Int.ofNat 9693733866370, Int.negSucc 3698193334901, Int.negSucc 3827444175245,
    Int.ofNat 8303803172562, Int.negSucc 8233756752471, Int.ofNat 5482129089195, Int.negSucc 2639561244781, Int.ofNat 940412342189, Int.negSucc 255294650622, Int.ofNat 56195806882, Int.negSucc 9029853102,
    Int.negSucc 463832933, Int.ofNat 574019650, Int.ofNat 373336351, Int.negSucc 490161545, Int.ofNat 188580904, Int.ofNat 8935534, Int.ofNat 40328712, Int.negSucc 95308622,
    Int.negSucc 8805055, Int.ofNat 135848609, Int.negSucc 160986056, Int.ofNat 117742099, Int.negSucc 62580089, Int.ofNat 9698765, Int.ofNat 39445552, Int.negSucc 81362978,
    Int.ofNat 95961688, Int.negSucc 60136586, Int.negSucc 5976502, Int.ofNat 52696994, Int.negSucc 57997518, Int.ofNat 33940285, Int.ofNat 388988, Int.negSucc 26295798,
    Int.ofNat 29385874, Int.negSucc 12401287, Int.negSucc 6678245, Int.ofNat 13392404, Int.negSucc 8079882, Int.negSucc 33605, Int.ofNat 3938198, Int.negSucc 3151739,
    Int.ofNat 789020, Int.ofNat 661695, Int.negSucc 800751, Int.ofNat 367023, Int.negSucc 9051, Int.negSucc 105572, Int.ofNat 79746, Int.negSucc 30232,
    Int.ofNat 2516, Int.ofNat 4936, Int.negSucc 4035, Int.ofNat 1933, Int.negSucc 671, Int.ofNat 171, Int.negSucc 27, Int.negSucc 0,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 64115491535, Int.negSucc 1768193064237, Int.ofNat 4728382691617, Int.negSucc 3726795852280, Int.negSucc 2736184780922, Int.ofNat 10743455339622, Int.negSucc 14818674670929, Int.ofNat 12940533191373,
    Int.negSucc 7563368625709, Int.ofNat 2543990386437, Int.ofNat 91696929922, Int.negSucc 681388940385, Int.ofNat 445500006114, Int.negSucc 179147814697, Int.ofNat 58979072385, Int.negSucc 18207353261,
    Int.ofNat 2848819508, Int.ofNat 1458742523, Int.negSucc 759822606, Int.negSucc 243619702, Int.ofNat 324626260, Int.negSucc 46105292, Int.negSucc 59984665, Int.negSucc 70763016,
    Int.ofNat 180607084, Int.negSucc 127518083, Int.ofNat 19863113, Int.ofNat 37667836, Int.negSucc 57743854, Int.ofNat 69790173, Int.negSucc 72071631, Int.ofNat 53701938,
    Int.negSucc 8617914, Int.negSucc 43597833, Int.ofNat 64209078, Int.negSucc 43390902, Int.ofNat 7395793, Int.ofNat 20111382, Int.negSucc 30998792, Int.ofNat 23145076,
    Int.negSucc 3206201, Int.negSucc 12908773, Int.ofNat 14608339, Int.negSucc 5783873, Int.negSucc 2891351, Int.ofNat 5403318, Int.negSucc 3080365, Int.ofNat 48011,
    Int.ofNat 1268270, Int.negSucc 998529, Int.ofNat 285176, Int.ofNat 133432, Int.negSucc 189740, Int.ofNat 97611, Int.negSucc 17468, Int.negSucc 12527,
    Int.ofNat 12873, Int.negSucc 6201, Int.ofNat 1685, Int.negSucc 10, Int.negSucc 272, Int.ofNat 179, Int.negSucc 77, Int.ofNat 26,
    Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 205929484093, Int.ofNat 1159244712435, Int.negSucc 1389456789963, Int.negSucc 1879966404538, Int.ofNat 7736229618065, Int.negSucc 11492530145482, Int.ofNat 9722239131855, Int.negSucc 3810970200994,
    Int.negSucc 1885795323751, Int.ofNat 4357022191426, Int.negSucc 3808860161833, Int.ofNat 2161317035397, Int.negSucc 874649763779, Int.ofNat 267379562657, Int.negSucc 69061416526, Int.ofNat 15881313187,
    Int.negSucc 1334964219, Int.negSucc 1143279406, Int.ofNat 170302675, Int.ofNat 459558280, Int.negSucc 295755099, Int.negSucc 8998902, Int.ofNat 47947142, Int.ofNat 61098006,
    Int.negSucc 63152365, Int.negSucc 35733598, Int.ofNat 96963650, Int.negSucc 85312664, Int.ofNat 48903713, Int.negSucc 19514931, Int.negSucc 3393685, Int.ofNat 28590870,
    Int.negSucc 51361473, Int.ofNat 50186178, Int.negSucc 18600770, Int.negSucc 17761020, Int.ofNat 33296015, Int.negSucc 27189114, Int.ofNat 10374282, Int.ofNat 7359666,
    Int.negSucc 16727458, Int.ofNat 13068841, Int.negSucc 2009574, Int.negSucc 6140823, Int.ofNat 6637787, Int.negSucc 2478239, Int.negSucc 1188073, Int.ofNat 2093144,
    Int.negSucc 1143856, Int.ofNat 47895, Int.ofNat 390014, Int.negSucc 307993, Int.ofNat 100980, Int.ofNat 18942, Int.negSucc 41897, Int.ofNat 25168,
    Int.negSucc 7897, Int.ofNat 12, Int.ofNat 1612, Int.negSucc 1135, Int.ofNat 514, Int.negSucc 177, Int.ofNat 48, Int.negSucc 10,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p7 : List (List Int) := [
  [
    Int.negSucc 230839550722, Int.ofNat 1019691277380, Int.negSucc 2072856358143, Int.ofNat 2298789685066, Int.negSucc 867349107893, Int.negSucc 1730094728129, Int.ofNat 4016554126377, Int.negSucc 4755707368981,
    Int.ofNat 3881857341386, Int.negSucc 2303554058780, Int.ofNat 979477843355, Int.negSucc 275854850958, Int.ofNat 38459836028, Int.ofNat 4904893012, Int.negSucc 5861970134, Int.ofNat 3488625055,
    Int.negSucc 1094893284, Int.negSucc 281547597, Int.ofNat 368170767, Int.negSucc 58044085, Int.negSucc 92576085, Int.ofNat 60838303, Int.ofNat 3204676, Int.ofNat 14279532,
    Int.negSucc 71974046, Int.ofNat 79953964, Int.negSucc 39224284, Int.negSucc 1067013, Int.ofNat 23105201, Int.negSucc 33980782, Int.ofNat 38706500, Int.negSucc 35746871,
    Int.ofNat 19051687, Int.ofNat 9398894, Int.negSucc 30911586, Int.ofNat 30436874, Int.negSucc 14196364, Int.negSucc 3427831, Int.ofNat 14491440, Int.negSucc 15838545,
    Int.ofNat 7932567, Int.ofNat 2733258, Int.negSucc 8107132, Int.ofNat 6102501, Int.negSucc 992380, Int.negSucc 2321148, Int.ofNat 2453392, Int.negSucc 970996,
    Int.negSucc 256544, Int.ofNat 583551, Int.negSucc 355043, Int.ofNat 70241, Int.ofNat 59187, Int.negSucc 63616, Int.ofNat 30074, Int.negSucc 5782,
    Int.negSucc 2715, Int.ofNat 3075, Int.negSucc 1592, Int.ofNat 548, Int.negSucc 119, Int.ofNat 3, Int.ofNat 10, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10533077933, Int.negSucc 384082720144, Int.ofNat 702109752761, Int.ofNat 257069588651, Int.negSucc 2390639650121, Int.ofNat 4115531195247, Int.negSucc 4028889227116, Int.ofNat 2298723945241,
    Int.negSucc 287697323809, Int.negSucc 852755328058, Int.ofNat 978149645042, Int.negSucc 616789090198, Int.ofNat 265478574727, Int.negSucc 84986033529, Int.ofNat 23221275796, Int.negSucc 5884439561,
    Int.ofNat 634933309, Int.ofNat 459096304, Int.negSucc 118312856, Int.negSucc 173167426, Int.ofNat 141320048, Int.negSucc 19917552, Int.negSucc 9727013, Int.negSucc 31333032,
    Int.ofNat 38729712, Int.ofNat 2668232, Int.negSucc 38462739, Int.ofNat 42825089, Int.negSucc 31079162, Int.ofNat 18684994, Int.negSucc 6919884, Int.negSucc 7329144,
    Int.ofNat 22392280, Int.negSucc 28191552, Int.ofNat 17598942, Int.ofNat 988285, Int.negSucc 13554578, Int.ofNat 15635572, Int.negSucc 10248938, Int.ofNat 1256710,
    Int.ofNat 6458212, Int.negSucc 8254597, Int.ofNat 4226219, Int.ofNat 977066, Int.negSucc 3275196, Int.ofNat 2382177, Int.negSucc 463067, Int.negSucc 672933,
    Int.ofNat 732024, Int.negSucc 318408, Int.negSucc 13824, Int.ofNat 114171, Int.negSucc 79980, Int.ofNat 26281, Int.ofNat 1632, Int.negSucc 7251,
    Int.ofNat 4626, Int.negSucc 1712, Int.ofNat 320, Int.ofNat 62, Int.negSucc 82, Int.ofNat 41, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 248215506625, Int.negSucc 497674749251, Int.ofNat 525191142295, Int.negSucc 577626364562, Int.ofNat 548418827408, Int.negSucc 318064377852, Int.negSucc 74920010245, Int.ofNat 427400268019,
    Int.negSucc 558058385630, Int.ofNat 462292231394, Int.negSucc 273991033942, Int.ofNat 120278311787, Int.negSucc 40417608915, Int.ofNat 11338766888, Int.negSucc 2833087213, Int.ofNat 354451237,
    Int.ofNat 155173142, Int.negSucc 14716448, Int.negSucc 99439339, Int.ofNat 66866693, Int.negSucc 864318, Int.negSucc 20401200, Int.ofNat 8032018, Int.negSucc 7422254,
    Int.ofNat 25575234, Int.negSucc 35836834, Int.ofNat 26514477, Int.negSucc 9285826, Int.negSucc 4464132, Int.ofNat 13219169, Int.negSucc 18430717, Int.ofNat 19516765,
    Int.negSucc 14025249, Int.ofNat 1726837, Int.ofNat 10767135, Int.negSucc 15260069, Int.ofNat 11001833, Int.negSucc 3067242, Int.negSucc 4087898, Int.ofNat 7694420,
    Int.negSucc 6349100, Int.ofNat 1650823, Int.ofNat 2487973, Int.negSucc 3461394, Int.ofNat 1865796, Int.ofNat 88422, Int.negSucc 955452, Int.ofNat 765187,
    Int.negSucc 240505, Int.negSucc 93639, Int.ofNat 155521, Int.negSucc 88400, Int.ofNat 20293, Int.ofNat 8944, Int.negSucc 11391, Int.ofNat 5972,
    Int.negSucc 1762, Int.ofNat 68, Int.ofNat 255, Int.negSucc 175, Int.ofNat 75, Int.negSucc 24, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 65137692184, Int.negSucc 133136163090, Int.ofNat 141626349701, Int.negSucc 157391878537, Int.ofNat 182404052914, Int.negSucc 209579309076, Int.ofNat 219648608626, Int.negSucc 195995751610,
    Int.ofNat 142676700714, Int.negSucc 82514981383, Int.ofNat 37293113287, Int.negSucc 13213926885, Int.ofNat 3853901739, Int.negSucc 965813755, Int.ofNat 133998488, Int.ofNat 37939084,
    Int.negSucc 2747683, Int.negSucc 24693577, Int.ofNat 5011082, Int.ofNat 20297561, Int.negSucc 27397721, Int.ofNat 21369485, Int.negSucc 16803682, Int.ofNat 17104435,
    Int.negSucc 12933507, Int.ofNat 1964918, Int.ofNat 9604297, Int.negSucc 15896151, Int.ofNat 16572520, Int.negSucc 13409227, Int.ofNat 7422615, Int.ofNat 374527,
    Int.negSucc 8140605, Int.ofNat 12476007, Int.negSucc 10595262, Int.ofNat 4009986, Int.ofNat 2751603, Int.negSucc 6512487, Int.ofNat 6511232, Int.negSucc 3425469,
    Int.negSucc 695654, Int.ofNat 3219549, Int.negSucc 2992523, Int.ofNat 1103395, Int.ofNat 571621, Int.negSucc 1078982, Int.ofNat 693142, Int.negSucc 134568,
    Int.negSucc 161150, Int.ofNat 179565, Int.negSucc 87794, Int.ofNat 12289, Int.ofNat 15634, Int.negSucc 14744, Int.ofNat 6940, Int.negSucc 1705,
    Int.negSucc 197, Int.ofNat 446, Int.negSucc 266, Int.ofNat 108, Int.negSucc 33, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 43263319848, Int.ofNat 85820603605, Int.negSucc 83603458876, Int.ofNat 79602066219, Int.negSucc 73234575392, Int.ofNat 63564554593, Int.negSucc 50167908206, Int.ofNat 34513578681,
    Int.negSucc 19889196351, Int.ofNat 9299855668, Int.negSucc 3472934552, Int.ofNat 1051884237, Int.negSucc 257143770, Int.ofNat 27520202, Int.ofNat 21947217, Int.negSucc 15213734,
    Int.ofNat 9600227, Int.negSucc 14614313, Int.ofNat 18961808, Int.negSucc 16650874, Int.ofNat 9892656, Int.negSucc 3586637, Int.negSucc 1159100, Int.ofNat 5891209,
    Int.negSucc 10994428, Int.ofNat 13779664, Int.negSucc 12551296, Int.ofNat 8095001, Int.negSucc 2247319, Int.negSucc 3441584, Int.ofNat 7756081, Int.negSucc 9567313,
    Int.ofNat 8144494, Int.negSucc 3691738, Int.negSucc 1805306, Int.ofNat 5507230, Int.negSucc 6012732, Int.ofNat 3885744, Int.negSucc 587995, Int.negSucc 2195891,
    Int.ofNat 3129824, Int.negSucc 2107659, Int.ofNat 313019, Int.ofNat 898041, Int.negSucc 1046128, Int.ofNat 543466, Int.negSucc 19786, Int.negSucc 209087,
    Int.ofNat 185071, Int.negSucc 78666, Int.ofNat 2956, Int.ofNat 21186, Int.negSucc 17018, Int.ofNat 7415, Int.negSucc 1522, Int.negSucc 465,
    Int.ofNat 621, Int.negSucc 349, Int.ofNat 138, Int.negSucc 42, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9947915333, Int.negSucc 19456940855, Int.ofNat 18159794971, Int.negSucc 16072282279, Int.ofNat 13320770779, Int.negSucc 10128355874, Int.ofNat 6862642070, Int.negSucc 4003265621,
    Int.ofNat 1940594919, Int.negSucc 758166650, Int.ofNat 232267984, Int.negSucc 48657514, Int.negSucc 4244161, Int.ofNat 14576483, Int.negSucc 11316479, Int.ofNat 7842950,
    Int.negSucc 5922361, Int.ofNat 3799456, Int.ofNat 175455, Int.negSucc 4392448, Int.ofNat 7716656, Int.negSucc 9421083, Int.ofNat 9789750, Int.negSucc 9051382,
    Int.ofNat 6630451, Int.negSucc 2769576, Int.negSucc 1659310, Int.ofNat 5309895, Int.negSucc 7337216, Int.ofNat 7363517, Int.negSucc 5417431, Int.ofNat 2056724,
    Int.ofNat 1704321, Int.negSucc 4512955, Int.ofNat 5210138, Int.negSucc 3715756, Int.ofNat 1078892, Int.ofNat 1371566, Int.negSucc 2659273, Int.ofNat 2422653,
    Int.negSucc 1096936, Int.negSucc 325759, Int.ofNat 1025886, Int.negSucc 887216, Int.ofNat 354123, Int.ofNat 83835, Int.negSucc 232822, Int.ofNat 173441,
    Int.negSucc 62926, Int.negSucc 6646, Int.ofNat 25163, Int.negSucc 18053, Int.ofNat 7352, Int.negSucc 1214, Int.negSucc 720, Int.ofNat 768,
    Int.negSucc 416, Int.ofNat 163, Int.negSucc 49, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1476334367, Int.ofNat 2856166780, Int.negSucc 2579523241, Int.ofNat 2159296205, Int.negSucc 1653827737, Int.ofNat 1135420913, Int.negSucc 679905396, Int.ofNat 342791098,
    Int.negSucc 140183913, Int.ofNat 43691830, Int.negSucc 8937305, Int.negSucc 666036, Int.ofNat 849029, Int.ofNat 1000889, Int.negSucc 3446316, Int.ofNat 4816237,
    Int.negSucc 6242374, Int.ofNat 7209162, Int.negSucc 7688192, Int.ofNat 7222336, Int.negSucc 5729958, Int.ofNat 3633041, Int.negSucc 1013801, Int.negSucc 1624211,
    Int.ofNat 4090049, Int.negSucc 5692924, Int.ofNat 6049696, Int.negSucc 5045905, Int.ofNat 2943718, Int.negSucc 299549, Int.negSucc 2210285, Int.ofNat 3870580,
    Int.negSucc 4195073, Int.ofNat 3099336, Int.negSucc 1081353, Int.negSucc 942538, Int.ofNat 2168425, Int.negSucc 2272178, Int.ofNat 1433771, Int.negSucc 215970,
    Int.negSucc 711039, Int.ofNat 966212, Int.negSucc 652154, Int.ofNat 164299, Int.ofNat 160443, Int.negSucc 231620, Int.ofNat 148389, Int.negSucc 43422,
    Int.negSucc 15331, Int.ofNat 27283, Int.negSucc 17845, Int.ofNat 6784, Int.negSucc 807, Int.negSucc 945, Int.ofNat 877, Int.negSucc 463,
    Int.ofNat 180, Int.negSucc 55, Int.ofNat 12, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 166223535, Int.negSucc 318550437, Int.ofNat 279957439, Int.negSucc 223709876, Int.ofNat 160853785, Int.negSucc 102036954, Int.ofNat 56446699, Int.negSucc 27059148,
    Int.ofNat 12445628, Int.negSucc 6667713, Int.ofNat 5448870, Int.negSucc 5310885, Int.ofNat 5734123, Int.negSucc 5656949, Int.ofNat 5410580, Int.negSucc 4651683,
    Int.ofNat 3678059, Int.negSucc 2344639, Int.ofNat 722724, Int.ofNat 961474, Int.negSucc 2618960, Int.ofNat 3849564, Int.negSucc 4616572, Int.ofNat 4654946,
    Int.negSucc 3961937, Int.ofNat 2573526, Int.negSucc 736639, Int.negSucc 1128847, Int.ofNat 2626657, Int.negSucc 3382857, Int.ofNat 3230282, Int.negSucc 2231777,
    Int.ofNat 716884, Int.ofNat 803364, Int.negSucc 1800697, Int.ofNat 1984368, Int.negSucc 1430699, Int.ofNat 493452, Int.ofNat 377297, Int.negSucc 828972,
    Int.ofNat 771881, Int.negSucc 397031, Int.ofNat 5795, Int.ofNat 201687, Int.negSucc 208832, Int.ofNat 115146, Int.negSucc 23294, Int.negSucc 22048,
    Int.ofNat 27476, Int.negSucc 16540, Int.ofNat 5816, Int.negSucc 346, Int.negSucc 1124, Int.ofNat 942, Int.negSucc 486, Int.ofNat 188,
    Int.negSucc 57, Int.ofNat 13, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p8 : List (List Int) := [
  [
    Int.negSucc 16917761, Int.ofNat 32364951, Int.negSucc 28166530, Int.ofNat 22400467, Int.negSucc 16202702, Int.ofNat 10918925, Int.negSucc 7051463, Int.ofNat 4805860,
    Int.negSucc 3538635, Int.ofNat 2872929, Int.negSucc 2234684, Int.ofNat 1637508, Int.negSucc 846438, Int.ofNat 31372, Int.ofNat 905596, Int.negSucc 1775224,
    Int.ofNat 2606021, Int.negSucc 3248013, Int.ofNat 3646643, Int.negSucc 3703223, Int.ofNat 3359322, Int.negSucc 2638228, Int.ofNat 1576668, Int.negSucc 328919,
    Int.negSucc 948316, Int.ofNat 2011412, Int.negSucc 2664423, Int.ofNat 2757768, Int.negSucc 2278520, Int.ofNat 1340913, Int.negSucc 188141, Int.negSucc 869956,
    Int.ofNat 1545361, Int.negSucc 1667799, Int.ofNat 1261442, Int.negSucc 544283, Int.negSucc 177376, Int.ofNat 643518, Int.negSucc 736258, Int.ofNat 515520,
    Int.negSucc 170238, Int.negSucc 102655, Int.ofNat 207640, Int.negSucc 170986, Int.ofNat 79389, Int.negSucc 5329, Int.negSucc 26119, Int.ofNat 25906,
    Int.negSucc 14400, Int.ofNat 4594, Int.ofNat 116, Int.negSucc 1245, Int.ofNat 961, Int.negSucc 486, Int.ofNat 188, Int.negSucc 57,
    Int.ofNat 13, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1085065, Int.negSucc 2075633, Int.ofNat 1574635, Int.negSucc 1036445, Int.ofNat 304582, Int.ofNat 216929, Int.negSucc 815759, Int.ofNat 1145231,
    Int.negSucc 1625827, Int.ofNat 1878713, Int.negSucc 2320455, Int.ofNat 2519953, Int.negSucc 2845650, Int.ofNat 2900063, Int.negSucc 2962696, Int.ofNat 2755442,
    Int.negSucc 2439522, Int.ofNat 1908669, Int.negSucc 1215836, Int.ofNat 433004, Int.ofNat 432335, Int.negSucc 1196108, Int.ofNat 1842297, Int.negSucc 2197968,
    Int.ofNat 2243053, Int.negSucc 1931608, Int.ofNat 1313730, Int.negSucc 513408, Int.negSucc 318306, Int.ofNat 989884, Int.negSucc 1360741, Int.ofNat 1355849,
    Int.negSucc 1010186, Int.ofNat 457583, Int.ofNat 107749, Int.negSucc 506054, Int.ofNat 640790, Int.negSucc 525622, Int.ofNat 265780, Int.negSucc 2655,
    Int.negSucc 156863, Int.ofNat 185343, Int.negSucc 126116, Int.ofNat 46150, Int.ofNat 8519, Int.negSucc 27353, Int.ofNat 22942, Int.negSucc 11757,
    Int.ofNat 3282, Int.ofNat 529, Int.negSucc 1300, Int.ofNat 935, Int.negSucc 464, Int.ofNat 178, Int.negSucc 54, Int.ofNat 12,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1046148, Int.negSucc 2110298, Int.ofNat 2133715, Int.negSucc 2173069, Int.ofNat 2201962, Int.negSucc 2207679, Int.ofNat 2197890, Int.negSucc 2131672,
    Int.ofNat 2056209, Int.negSucc 1892086, Int.ofNat 1718495, Int.negSucc 1429279, Int.ofNat 1126990, Int.negSucc 708314, Int.ofNat 282697, Int.ofNat 215680,
    Int.negSucc 690827, Int.ofNat 1148861, Int.negSucc 1523682, Int.ofNat 1769630, Int.negSucc 1862304, Int.ofNat 1750734, Int.negSucc 1460257, Int.ofNat 993607,
    Int.negSucc 424260, Int.negSucc 169258, Int.ofNat 691464, Int.negSucc 1042665, Int.ofNat 1169610, Int.negSucc 1049134, Int.ofNat 728611, Int.negSucc 297580,
    Int.negSucc 124182, Int.ofNat 426678, Int.negSucc 544349, Int.ofNat 478161, Int.negSucc 289381, Int.ofNat 70121, Int.ofNat 95587, Int.negSucc 164690,
    Int.ofNat 145785, Int.negSucc 81894, Int.ofNat 19012, Int.ofNat 17368, Int.negSucc 26035, Int.ofNat 19084, Int.negSucc 8953, Int.ofNat 2033,
    Int.ofNat 851, Int.negSucc 1288, Int.ofNat 873, Int.negSucc 426, Int.ofNat 163, Int.negSucc 49, Int.ofNat 11, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 304967, Int.ofNat 626674, Int.negSucc 555662, Int.ofNat 519690, Int.negSucc 388997, Int.ofNat 299389, Int.negSucc 106868, Int.negSucc 33379,
    Int.ofNat 279120, Int.negSucc 458245, Int.ofNat 731856, Int.negSucc 922835, Int.ofNat 1176043, Int.negSucc 1330581, Int.ofNat 1493395, Int.negSucc 1545542,
    Int.ofNat 1543701, Int.negSucc 1431668, Int.ofNat 1223218, Int.negSucc 930397, Int.ofNat 551238, Int.negSucc 149619, Int.negSucc 263593, Int.ofNat 609424,
    Int.negSucc 861230, Int.ofNat 969821, Int.negSucc 924296, Int.ofNat 737138, Int.negSucc 445874, Int.ofNat 116434, Int.ofNat 182039, Int.negSucc 386271,
    Int.ofNat 461365, Int.negSucc 408914, Int.ofNat 266631, Int.negSucc 93630, Int.negSucc 51726, Int.ofNat 131996, Int.negSucc 141044, Int.ofNat 100484,
    Int.negSucc 44127, Int.negSucc 270, Int.ofNat 21353, Int.negSucc 22805, Int.ofNat 14872, Int.negSucc 6287, Int.ofNat 961, Int.ofNat 1059,
    Int.negSucc 1217, Int.ofNat 782, Int.negSucc 375, Int.ofNat 142, Int.negSucc 43, Int.ofNat 9, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 503863, Int.ofNat 1010579, Int.negSucc 1030020, Int.ofNat 1049045, Int.negSucc 1090354, Int.ofNat 1113610, Int.negSucc 1167972, Int.ofNat 1177858,
    Int.negSucc 1226417, Int.ofNat 1200838, Int.negSucc 1215250, Int.ofNat 1131224, Int.negSucc 1079195, Int.ofNat 920583, Int.negSucc 779002, Int.ofNat 548562,
    Int.negSucc 322803, Int.ofNat 54648, Int.ofNat 205190, Int.negSucc 442161, Int.ofNat 644894, Int.negSucc 765160, Int.ofNat 816606, Int.negSucc 762881,
    Int.ofNat 630408, Int.negSucc 426669, Int.ofNat 186050, Int.ofNat 48080, Int.negSucc 242381, Int.ofNat 359182, Int.negSucc 388158, Int.ofNat 332879,
    Int.negSucc 219621, Int.ofNat 85530, Int.ofNat 31362, Int.negSucc 104243, Int.ofNat 124631, Int.negSucc 102362, Int.ofNat 58735, Int.negSucc 15998,
    Int.negSucc 11671, Int.ofNat 21371, Int.negSucc 18475, Int.ofNat 10792, Int.negSucc 3980, Int.ofNat 134, Int.ofNat 1150, Int.negSucc 1099,
    Int.ofNat 673, Int.negSucc 317, Int.ofNat 120, Int.negSucc 36, Int.ofNat 8, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 407142, Int.negSucc 821129, Int.ofNat 793528, Int.negSucc 778212, Int.ofNat 728388, Int.negSucc 686940, Int.ofNat 611506, Int.negSucc 539074,
    Int.ofNat 435054, Int.negSucc 329185, Int.ofNat 197784, Int.negSucc 63142, Int.negSucc 85545, Int.ofNat 232267, Int.negSucc 375429, Int.ofNat 503360,
    Int.negSucc 606069, Int.ofNat 675192, Int.negSucc 699736, Int.ofNat 676388, Int.negSucc 601674, Int.ofNat 481650, Int.negSucc 325568, Int.ofNat 151338,
    Int.ofNat 21854, Int.negSucc 170094, Int.ofNat 276123, Int.negSucc 325035, Int.ofNat 315792, Int.negSucc 255221, Int.ofNat 162088, Int.negSucc 59580,
    Int.negSucc 28883, Int.ofNat 86399, Int.negSucc 106571, Int.ofNat 94226, Int.negSucc 62280, Int.ofNat 26165, Int.ofNat 1902, Int.negSucc 16445,
    Int.ofNat 18715, Int.negSucc 13839, Int.ofNat 7210, Int.negSucc 2156, Int.negSucc 425, Int.ofNat 1136, Int.negSucc 950, Int.ofNat 558,
    Int.negSucc 258, Int.ofNat 97, Int.negSucc 29, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 38915, Int.negSucc 80535, Int.ofNat 99409, Int.negSucc 120778, Int.ofNat 162186, Int.negSucc 197645, Int.ofNat 259370, Int.negSucc 302208,
    Int.ofNat 377028, Int.negSucc 417649, Int.ofNat 491815, Int.negSucc 517571, Int.ofNat 571209, Int.negSucc 567904, Int.ofNat 579225, Int.negSucc 535267,
    Int.ofNat 489366, Int.negSucc 402454, Int.ofNat 302414, Int.negSucc 186381, Int.ofNat 60110, Int.ofNat 53320, Int.negSucc 159066, Int.ofNat 229739,
    Int.negSucc 271563, Int.ofNat 272527, Int.negSucc 238884, Int.ofNat 178846, Int.negSucc 102452, Int.ofNat 27026, Int.ofNat 36180, Int.negSucc 76400,
    Int.ofNat 90707, Int.negSucc 81948, Int.ofNat 58152, Int.negSucc 29413, Int.ofNat 4633, Int.ofNat 10941, Int.negSucc 16511, Int.ofNat 14713,
    Int.negSucc 9534, Int.ofNat 4336, Int.negSucc 846, Int.negSucc 739, Int.ofNat 1042, Int.negSucc 787, Int.ofNat 445, Int.negSucc 203,
    Int.ofNat 75, Int.negSucc 22, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 225881, Int.ofNat 457350, Int.negSucc 452927, Int.ofNat 457343, Int.negSucc 454203, Int.ofNat 453234, Int.negSucc 449092, Int.ofNat 437240,
    Int.negSucc 427511, Int.ofNat 399149, Int.negSucc 377769, Int.ofNat 329093, Int.negSucc 290597, Int.ofNat 222278, Int.negSucc 165265, Int.ofNat 84943,
    Int.negSucc 15936, Int.negSucc 61129, Int.ofNat 126065, Int.negSucc 180185, Int.ofNat 219488, Int.negSucc 234277, Int.ofNat 231761, Int.negSucc 203961,
    Int.ofNat 161565, Int.negSucc 106793, Int.ofNat 48386, Int.ofNat 4050, Int.negSucc 45833, Int.ofNat 69979, Int.negSucc 77045, Int.ofNat 68494,
    Int.negSucc 49849, Int.ofNat 27436, Int.negSucc 7209, Int.negSucc 6872, Int.ofNat 13523, Int.negSucc 13875, Int.ofNat 10462, Int.negSucc 5960,
    Int.ofNat 2231, Int.negSucc 9, Int.negSucc 855, Int.ofNat 897, Int.negSucc 625, Int.ofNat 342, Int.negSucc 153, Int.ofNat 56,
    Int.negSucc 16, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p9 : List (List Int) := [
  [
    Int.ofNat 131185, Int.negSucc 262089, Int.ofNat 252464, Int.negSucc 242582, Int.ofNat 222479, Int.negSucc 203080, Int.ofNat 172112, Int.negSucc 143574,
    Int.ofNat 102432, Int.negSucc 66297, Int.ofNat 17872, Int.ofNat 22210, Int.negSucc 71946, Int.ofNat 109691, Int.negSucc 151771, Int.ofNat 178818,
    Int.negSucc 203097, Int.ofNat 211222, Int.negSucc 210143, Int.ofNat 195006, Int.negSucc 168212, Int.ofNat 133199, Int.negSucc 90278, Int.ofNat 47629,
    Int.negSucc 5796, Int.negSucc 27638, Int.ofNat 51776, Int.negSucc 63696, Int.ofNat 64048, Int.negSucc 54980, Int.ofNat 39670, Int.negSucc 22366,
    Int.ofNat 6664, Int.ofNat 4785, Int.negSucc 10933, Int.ofNat 12236, Int.negSucc 10204, Int.ofNat 6699, Int.negSucc 3282, Int.ofNat 837,
    Int.ofNat 445, Int.negSucc 830, Int.ofNat 729, Int.negSucc 476, Int.ofNat 252, Int.negSucc 111, Int.ofNat 41, Int.negSucc 12,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8627, Int.negSucc 21889, Int.ofNat 24231, Int.negSucc 34354, Int.ofNat 44374, Int.negSucc 57843, Int.ofNat 75075, Int.negSucc 89082,
    Int.ofNat 111356, Int.negSucc 122468, Int.ofNat 145516, Int.negSucc 150023, Int.ofNat 167764, Int.negSucc 162508, Int.ofNat 168499, Int.negSucc 152128,
    Int.ofNat 142262, Int.negSucc 116435, Int.ofNat 91914, Int.negSucc 61730, Int.ofNat 30286, Int.negSucc 3246, Int.negSucc 23394, Int.ofNat 40009,
    Int.negSucc 52211, Int.ofNat 54756, Int.negSucc 50883, Int.ofNat 41820, Int.negSucc 28942, Int.ofNat 16062, Int.negSucc 4245, Int.negSucc 4271,
    Int.ofNat 9134, Int.negSucc 10487, Int.ofNat 9251, Int.negSucc 6639, Int.ofNat 3787, Int.negSucc 1473, Int.ofNat 22, Int.ofNat 622,
    Int.negSucc 722, Int.ofNat 562, Int.negSucc 348, Int.ofNat 179, Int.negSucc 78, Int.ofNat 28, Int.negSucc 8, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62824, Int.ofNat 128740, Int.negSucc 125909, Int.ofNat 128394, Int.negSucc 126126, Int.ofNat 126690, Int.negSucc 124659, Int.ofNat 121755,
    Int.negSucc 119014, Int.ofNat 111241, Int.negSucc 106394, Int.ofNat 93059, Int.negSucc 84714, Int.ofNat 66466, Int.negSucc 54024, Int.ofNat 33268,
    Int.negSucc 17821, Int.negSucc 1515, Int.ofNat 16757, Int.negSucc 30360, Int.ofNat 40880, Int.negSucc 45835, Int.ofNat 48076, Int.negSucc 44419,
    Int.ofNat 38366, Int.negSucc 29325, Int.ofNat 19161, Int.negSucc 9686, Int.ofNat 1199, Int.ofNat 4570, Int.negSucc 8001, Int.ofNat 8906,
    Int.negSucc 8010, Int.ofNat 6044, Int.negSucc 3776, Int.ofNat 1788, Int.negSucc 390, Int.negSucc 369, Int.ofNat 625, Int.negSucc 578,
    Int.ofNat 412, Int.negSucc 244, Int.ofNat 123, Int.negSucc 52, Int.ofNat 18, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46573, Int.negSucc 92458, Int.ofNat 90139, Int.negSucc 86580, Int.ofNat 81091, Int.negSucc 74795, Int.ofNat 66065, Int.negSucc 57312,
    Int.ofNat 45599, Int.negSucc 35021, Int.ofNat 21191, Int.negSucc 9941, Int.negSucc 4354, Int.ofNat 14614, Int.negSucc 27042, Int.ofNat 34430,
    Int.negSucc 42507, Int.ofNat 45485, Int.negSucc 47504, Int.ofNat 45542, Int.negSucc 41521, Int.ofNat 35528, Int.negSucc 27571, Int.ofNat 19784,
    Int.negSucc 11338, Int.ofNat 4526, Int.ofNat 1305, Int.negSucc 5085, Int.ofNat 7107, Int.negSucc 7536, Int.ofNat 6693, Int.negSucc 5169,
    Int.ofNat 3399, Int.negSucc 1792, Int.ofNat 580, Int.ofNat 161, Int.negSucc 491, Int.ofNat 535, Int.negSucc 432, Int.ofNat 288,
    Int.negSucc 164, Int.ofNat 81, Int.negSucc 34, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14685, Int.ofNat 26770, Int.negSucc 26782, Int.ofNat 22152, Int.negSucc 19231, Int.ofNat 13315, Int.negSucc 7455, Int.ofNat 1199,
    Int.ofNat 7076, Int.negSucc 12541, Int.ofNat 22014, Int.negSucc 25513, Int.ofNat 34297, Int.negSucc 34912, Int.ofNat 40845, Int.negSucc 38295,
    Int.ofNat 39720, Int.negSucc 34607, Int.ofNat 31278, Int.negSucc 24962, Int.ofNat 18486, Int.negSucc 12575, Int.ofNat 5824, Int.negSucc 1564,
    Int.negSucc 2864, Int.ofNat 4929, Int.negSucc 6185, Int.ofNat 6250, Int.negSucc 5352, Int.ofNat 4235, Int.negSucc 2799, Int.ofNat 1578,
    Int.negSucc 597, Int.negSucc 41, Int.ofNat 370, Int.negSucc 463, Int.ofNat 413, Int.negSucc 304, Int.ofNat 192, Int.negSucc 106,
    Int.ofNat 51, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4107, Int.ofNat 10309, Int.negSucc 9193, Int.ofNat 11838, Int.negSucc 11956, Int.ofNat 14589, Int.negSucc 15968, Int.ofNat 17929,
    Int.negSucc 20295, Int.ofNat 20927, Int.negSucc 23661, Int.ofNat 22479, Int.negSucc 24688, Int.ofNat 21611, Int.negSucc 22378, Int.ofNat 17900,
    Int.negSucc 16701, Int.ofNat 11845, Int.negSucc 8948, Int.ofNat 4899, Int.negSucc 1424, Int.negSucc 1016, Int.ofNat 3620, Int.negSucc 4375,
    Int.ofNat 5225, Int.negSucc 4813, Int.ofNat 4160, Int.negSucc 3261, Int.ofNat 2123, Int.negSucc 1275, Int.ofNat 483, Int.ofNat 2,
    Int.negSucc 287, Int.ofNat 387, Int.negSucc 370, Int.ofNat 293, Int.negSucc 202, Int.ofNat 122, Int.negSucc 65, Int.ofNat 31,
    Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8596, Int.negSucc 17898, Int.ofNat 17041, Int.negSucc 17458, Int.ofNat 16535, Int.negSucc 16489, Int.ofNat 15531, Int.negSucc 14852,
    Int.ofNat 13839, Int.negSucc 12427, Int.ofNat 11310, Int.negSucc 9213, Int.ofNat 7950, Int.negSucc 5423, Int.ofNat 4029, Int.negSucc 1526,
    Int.ofNat 132, Int.ofNat 1817, Int.negSucc 2961, Int.ofNat 3971, Int.negSucc 4574, Int.ofNat 4597, Int.negSucc 4505, Int.ofNat 3861,
    Int.negSucc 3209, Int.ofNat 2379, Int.negSucc 1565, Int.ofNat 913, Int.negSucc 328, Int.negSucc 13, Int.ofNat 242, Int.negSucc 322,
    Int.ofNat 320, Int.negSucc 266, Int.ofNat 195, Int.negSucc 127, Int.ofNat 74, Int.negSucc 39, Int.ofNat 18, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6509, Int.ofNat 12732, Int.negSucc 12506, Int.ofNat 11754, Int.negSucc 10985, Int.ofNat 9843, Int.negSucc 8541, Int.ofNat 7125,
    Int.negSucc 5370, Int.ofNat 3854, Int.negSucc 1831, Int.ofNat 444, Int.ofNat 1550, Int.negSucc 2567, Int.ofNat 4177, Int.negSucc 4649,
    Int.ofNat 5560, Int.negSucc 5456, Int.ofNat 5536, Int.negSucc 4992, Int.ofNat 4384, Int.negSucc 3642, Int.ofNat 2721, Int.negSucc 2022,
    Int.ofNat 1205, Int.negSucc 697, Int.ofNat 221, Int.ofNat 48, Int.negSucc 205, Int.ofNat 277, Int.negSucc 267, Int.ofNat 231,
    Int.negSucc 176, Int.ofNat 121, Int.negSucc 76, Int.ofNat 43, Int.negSucc 22, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_M : List (List Int) := st_LHB_ccc3_p0 ++ st_LHB_ccc3_p1 ++ st_LHB_ccc3_p2 ++ st_LHB_ccc3_p3 ++ st_LHB_ccc3_p4 ++ st_LHB_ccc3_p5 ++ st_LHB_ccc3_p6 ++ st_LHB_ccc3_p7 ++ st_LHB_ccc3_p8 ++ st_LHB_ccc3_p9
private def st_LHB_ccc3 : List (List Int) × Nat := (st_LHB_ccc3_M, 1841900047849032958)
private theorem cert_LHB_ccc3_s0 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 0 (st_LHB_ccc3).1 1841298764886171691 = true := by decide +kernel
private theorem cert_LHB_ccc3_s1 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 16 (st_LHB_ccc3).1 115591208333478 = true := by decide +kernel
private theorem cert_LHB_ccc3_s2 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 32 (st_LHB_ccc3).1 1711098728181 = true := by decide +kernel
private theorem cert_LHB_ccc3_s3 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 48 (st_LHB_ccc3).1 69098302596 = true := by decide +kernel
private theorem cert_LHB_ccc3_s4 :
    bsCheckConv80Slice (bsPrepC2 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 64 (st_LHB_ccc3).1 915421 = true := by decide +kernel
private theorem cert_LHB_ccc3_sj :
    bsCheckConv80Join (bsPrepC2 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_ccc3 1841298764886171691 115591208333478 1711098728181 69098302596 915421 = true := by decide +kernel

private theorem cert_LHB_ccc3 :
    bTube2DEq (fStageC2Chunk false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc3 = true :=
  cert_fStageC2Chunk_split5 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs st_LHB_ccc3
    1841298764886171691 115591208333478 1711098728181 69098302596 915421 cert_LHB_ccc3_s0 cert_LHB_ccc3_s1 cert_LHB_ccc3_s2 cert_LHB_ccc3_s3 cert_LHB_ccc3_s4 cert_LHB_ccc3_sj
private def st_LHB_cc0_p0 : List (List Int) := [
  [
    Int.ofNat 9483324216152352968227, Int.negSucc 1925287687171149890256, Int.negSucc 36205194703571217499408, Int.ofNat 67594016671774939514434, Int.negSucc 72243105889395834821589, Int.ofNat 51355640748840269925101, Int.negSucc 21719945324176327233890, Int.negSucc 64742203970169808399,
    Int.ofNat 8221146043930353697978, Int.negSucc 6885588127972719769169, Int.ofNat 2871716803345302508297, Int.negSucc 198895015865444787352, Int.negSucc 586055288419799568809, Int.ofNat 443581384379881424693, Int.negSucc 179680971779902398466, Int.ofNat 45763243143939004955,
    Int.negSucc 7536583945306265023, Int.ofNat 919867192115108117, Int.negSucc 30238063005810329, Int.negSucc 51949530555933339, Int.negSucc 6818963956904327, Int.ofNat 10144036473203238, Int.ofNat 4465147673076844, Int.negSucc 1613099932527042,
    Int.negSucc 1638810399275437, Int.negSucc 11537090932733, Int.ofNat 420021114539841, Int.ofNat 270071476933113, Int.negSucc 135453115564896, Int.negSucc 134368873340220, Int.ofNat 95134001359972, Int.negSucc 26842798535863,
    Int.negSucc 15360072802070, Int.ofNat 56653246467392, Int.negSucc 81127593965980, Int.negSucc 24577751377800, Int.ofNat 119342678973698, Int.ofNat 7492205379364, Int.negSucc 95930340922865, Int.negSucc 7880643328451,
    Int.ofNat 52926184580957, Int.ofNat 8614044056921, Int.negSucc 21268942333941, Int.negSucc 5948705581470, Int.ofNat 6153926734140, Int.ofNat 2962704758439, Int.negSucc 1084828080330, Int.negSucc 1266132086379,
    Int.ofNat 21294190751, Int.ofNat 582379646309, Int.negSucc 36461763513, Int.negSucc 258151103375, Int.ofNat 122844969968, Int.ofNat 33498232408, Int.negSucc 76836606965, Int.ofNat 42713189012,
    Int.ofNat 180966925, Int.negSucc 14698674990, Int.ofNat 12264911713, Int.negSucc 4803919677, Int.ofNat 206170139, Int.ofNat 1182663454, Int.negSucc 825338530, Int.ofNat 643990021,
    Int.negSucc 160993425, Int.ofNat 118898314, Int.negSucc 11880196, Int.ofNat 12441775, Int.negSucc 200442, Int.ofNat 819756, Int.ofNat 24067, Int.ofNat 35001,
    Int.ofNat 1750, Int.ofNat 969, Int.ofNat 52, Int.ofNat 14, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 33057530512756212207775, Int.negSucc 79226541097754712594379, Int.ofNat 105982063978190507952752, Int.negSucc 120187039384850193567818, Int.ofNat 105166690556346183796340, Int.negSucc 66477967747888535384324, Int.ofNat 24457833796629581064688, Int.ofNat 3209799097863335621404,
    Int.negSucc 12243739979181440717990, Int.ofNat 9450339649053203270970, Int.negSucc 3813389643940361141118, Int.ofNat 256606621978205352106, Int.ofNat 750597985039628022842, Int.negSucc 553385209023621245998, Int.ofNat 214122339917106892350, Int.negSucc 49668613321055129103,
    Int.ofNat 6806742653475866437, Int.negSucc 730253954644468356, Int.negSucc 18507939225286531, Int.ofNat 99681284894358151, Int.ofNat 12980488726748675, Int.negSucc 20520765258548026, Int.negSucc 8540323135383529, Int.ofNat 3018341037899369,
    Int.ofNat 3543916094703395, Int.ofNat 177665271768084, Int.negSucc 1234843445221455, Int.negSucc 222994792228832, Int.ofNat 168936029608006, Int.ofNat 174325784320987, Int.ofNat 199612579785695, Int.negSucc 224464885662284,
    Int.negSucc 107859026669555, Int.ofNat 147834134424531, Int.negSucc 111091356137567, Int.negSucc 36562955894648, Int.ofNat 218330773543249, Int.negSucc 3795813800297, Int.negSucc 188745013567866, Int.negSucc 2950087296556,
    Int.ofNat 109016065422887, Int.ofNat 10518532018964, Int.negSucc 46639285742255, Int.negSucc 8648039984906, Int.ofNat 15603629126419, Int.ofNat 4056007593118, Int.negSucc 4349321046871, Int.negSucc 1034620458018,
    Int.ofNat 1108167241483, Int.negSucc 120757279826, Int.negSucc 161284350762, Int.ofNat 249069938597, Int.negSucc 145242384159, Int.negSucc 62272091802, Int.ofNat 110178343369, Int.negSucc 46285322889,
    Int.negSucc 5571696323, Int.ofNat 22442838445, Int.negSucc 13593563843, Int.ofNat 4383660436, Int.ofNat 183918707, Int.negSucc 1190813287, Int.ofNat 1312280171, Int.negSucc 324251891,
    Int.ofNat 369832524, Int.negSucc 12842189, Int.ofNat 54374621, Int.ofNat 3160951, Int.ofNat 4878316, Int.ofNat 458998, Int.ofNat 276896, Int.ofNat 27970,
    Int.ofNat 10023, Int.ofNat 944, Int.ofNat 228, Int.ofNat 15, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 71096641913892838844841, Int.ofNat 122361605681355711777636, Int.negSucc 74264277736047308556324, Int.ofNat 23283274323526400398576, Int.ofNat 9463478778675190494461, Int.negSucc 18918774994101920237475, Int.ofNat 13696335062482392034708, Int.negSucc 5402146841718326252888,
    Int.ofNat 462775234128975500317, Int.ofNat 726080394430677852937, Int.negSucc 281051556686612467008, Int.negSucc 194808079184644569523, Int.ofNat 298602557465566425547, Int.negSucc 204908508247330922049, Int.ofNat 97612408265127680118, Int.negSucc 34386094795003793105,
    Int.ofNat 8167465055075045924, Int.negSucc 946414511930437132, Int.ofNat 76533326929594481, Int.negSucc 75446258402310064, Int.negSucc 12744674352309497, Int.ofNat 19106570261460404, Int.ofNat 8925152286141941, Int.negSucc 3445126276370863,
    Int.negSucc 3766012370039322, Int.negSucc 208207983730871, Int.ofNat 1035616196937407, Int.ofNat 752113493030968, Int.negSucc 250845687255899, Int.negSucc 343871511861880, Int.ofNat 123031937278922, Int.negSucc 61414732021049,
    Int.ofNat 9274509764619, Int.ofNat 130952086508497, Int.negSucc 170393070828041, Int.negSucc 51280356230966, Int.ofNat 233203400098261, Int.ofNat 6697048974267, Int.negSucc 186056032735991, Int.negSucc 6447268893421,
    Int.ofNat 103217474679088, Int.ofNat 10812039809007, Int.negSucc 42001775607773, Int.negSucc 8229494824373, Int.ofNat 12448707961734, Int.ofNat 3852086126029, Int.negSucc 2279531122278, Int.negSucc 1262068278301,
    Int.negSucc 97809991823, Int.ofNat 399415597502, Int.ofNat 287508642860, Int.negSucc 210895789863, Int.negSucc 121810917637, Int.ofNat 115775564862, Int.ofNat 1197206646, Int.negSucc 42878326068,
    Int.ofNat 25839463769, Int.ofNat 2404183895, Int.negSucc 9249100928, Int.ofNat 6222485810, Int.negSucc 1779958087, Int.negSucc 382159637, Int.ofNat 1187838386, Int.negSucc 386380217,
    Int.ofNat 425284339, Int.negSucc 41030572, Int.ofNat 62947833, Int.ofNat 347339, Int.ofNat 5346086, Int.ofNat 321418, Int.ofNat 284546, Int.ofNat 24123,
    Int.ofNat 9737, Int.ofNat 876, Int.ofNat 211, Int.ofNat 15, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 20147261767850191678405, Int.ofNat 61785529632450346730405, Int.negSucc 107092112376250373563470, Int.ofNat 136424916523426397218213, Int.negSucc 124454197485171635193914, Int.ofNat 78762479310851902129085, Int.negSucc 27826678911970416228089, Int.negSucc 4609058823585713117843,
    Int.ofNat 13835410062898902288692, Int.negSucc 9482861906611625750294, Int.ofNat 2844045706589215919558, Int.ofNat 728690450760265640774, Int.negSucc 1339588742502845931755, Int.ofNat 811966326915346962031, Int.negSucc 308006131680224648201, Int.ofNat 78313699000451973780,
    Int.negSucc 12413454824828250545, Int.ofNat 747718525258092383, Int.ofNat 47252103934427371, Int.ofNat 35856636836887102, Int.ofNat 15643277529515470, Int.negSucc 14926946096594700, Int.negSucc 8916491821651093, Int.ofNat 2129584759094200,
    Int.ofNat 3986417361073593, Int.ofNat 661201745311839, Int.negSucc 1307090439936541, Int.negSucc 510769056014599, Int.ofNat 49760593448978, Int.ofNat 280111568019359, Int.ofNat 290605669574658, Int.negSucc 226596742380002,
    Int.negSucc 129623444174060, Int.ofNat 112191600867528, Int.negSucc 119804841869077, Int.ofNat 1159361847209, Int.ofNat 229843619052571, Int.negSucc 29503500416770, Int.negSucc 196456430330644, Int.ofNat 9489449942386,
    Int.ofNat 113326031358681, Int.ofNat 6864008905130, Int.negSucc 48602721516123, Int.negSucc 8964208707412, Int.ofNat 16233541822365, Int.ofNat 5481883492430, Int.negSucc 4519206797730, Int.negSucc 2418132358970,
    Int.ofNat 1355345209519, Int.ofNat 845424664234, Int.negSucc 626095691402, Int.negSucc 162414556882, Int.ofNat 326209061026, Int.negSucc 110166549817, Int.negSucc 93381962546, Int.ofNat 114349828069,
    Int.negSucc 34020750838, Int.negSucc 19567759641, Int.ofNat 28932046558, Int.negSucc 15038807393, Int.ofNat 2575594886, Int.ofNat 2421031117, Int.negSucc 2262541058, Int.ofNat 1749125540,
    Int.negSucc 557449016, Int.ofNat 322203442, Int.negSucc 53633714, Int.ofNat 31539950, Int.negSucc 2439295, Int.ofNat 1898065, Int.negSucc 38455, Int.ofNat 73760,
    Int.ofNat 1021, Int.ofNat 1869, Int.ofNat 57, Int.ofNat 29, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 110602409044981943880599, Int.negSucc 219212733772708523003471, Int.ofNat 206209429486262055232652, Int.negSucc 170378642522221067670217, Int.ofNat 111968632754152227899867, Int.negSucc 48182907073862994013491, Int.ofNat 849190856473135647272, Int.ofNat 19617003010057601965734,
    Int.negSucc 18676486562367064407432, Int.ofNat 9355699324263623621065, Int.negSucc 1658837797529749849041, Int.negSucc 1444865307202817165746, Int.ofNat 1518212466722284834761, Int.negSucc 765473091993139623270, Int.ofNat 240636318733780484214, Int.negSucc 44346245367026235269,
    Int.ofNat 2421866303743118692, Int.ofNat 777700647102684476, Int.negSucc 94628962951199623, Int.negSucc 14105308527918919, Int.negSucc 22804044170714079, Int.ofNat 4323186365786776, Int.ofNat 9638038086978308, Int.ofNat 308802584320470,
    Int.negSucc 3158221050347456, Int.negSucc 1210484790554072, Int.ofNat 607918960017264, Int.ofNat 957641863896129, Int.negSucc 47831279467888, Int.negSucc 305039815474175, Int.ofNat 26859932486465, Int.negSucc 126781972712602,
    Int.ofNat 50399427296483, Int.ofNat 148211171963029, Int.negSucc 175532370264756, Int.negSucc 27382655124661, Int.ofNat 224269386423218, Int.negSucc 27790947382997, Int.negSucc 179019217389114, Int.ofNat 19296976274785,
    Int.ofNat 101436355876617, Int.negSucc 2976808918475, Int.negSucc 42832542394243, Int.negSucc 2258413676547, Int.ofNat 13572979168349, Int.ofNat 1454981176299, Int.negSucc 2939621108835, Int.negSucc 169236813791,
    Int.ofNat 89328704215, Int.negSucc 192912328643, Int.ofNat 406504296548, Int.ofNat 49790718128, Int.negSucc 328380859192, Int.ofNat 106674873368, Int.ofNat 108110727424, Int.negSucc 111394097618,
    Int.ofNat 30481059432, Int.ofNat 24965026568, Int.negSucc 28159167734, Int.ofNat 13570552621, Int.negSucc 1975939464, Int.negSucc 2229312622, Int.ofNat 2761042528, Int.negSucc 1243562476,
    Int.ofNat 778079918, Int.negSucc 173040778, Int.ofNat 98985695, Int.negSucc 10993245, Int.ofNat 7384207, Int.negSucc 302716, Int.ofNat 349510, Int.ofNat 806,
    Int.ofNat 10737, Int.ofNat 276, Int.ofNat 212, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 51896755128568435915341, Int.ofNat 90332884330548795846501, Int.negSucc 56394397633431639413160, Int.ofNat 17256170978061002706134, Int.ofNat 12092359233889807817790, Int.negSucc 24613127327764094139284, Int.ofNat 22714867333015879045667, Int.negSucc 14001476525988277296421,
    Int.ofNat 5525775400836054333329, Int.negSucc 579942672520483997914, Int.negSucc 1021559525588123858491, Int.ofNat 896666663366836380340, Int.negSucc 396582222513904384197, Int.ofNat 81476036137005169289, Int.ofNat 18358279516613295369, Int.negSucc 21226309668193469561,
    Int.ofNat 7589462108739802711, Int.negSucc 931529221161705521, Int.negSucc 180521620470632912, Int.negSucc 7757132515203065, Int.ofNat 37695471501011705, Int.ofNat 12871133885137091, Int.negSucc 8480107007452161, Int.negSucc 5564305921940680,
    Int.ofNat 1501524293629394, Int.ofNat 2013131878585608, Int.negSucc 7469045571165, Int.negSucc 430237876052919, Int.negSucc 356080614627153, Int.ofNat 125220815668929, Int.ofNat 306653627378058, Int.negSucc 169424394099038,
    Int.negSucc 62474745261812, Int.ofNat 83384395431826, Int.negSucc 153754666250129, Int.ofNat 38364112318511, Int.ofNat 229680766690670, Int.negSucc 68289767369815, Int.negSucc 187921185649268, Int.ofNat 37403339975689,
    Int.ofNat 108312424369986, Int.negSucc 8066122934763, Int.negSucc 47093935938520, Int.negSucc 2580349242088, Int.ofNat 15946035476489, Int.ofNat 3083567507279, Int.negSucc 4351155841458, Int.negSucc 1506937988647,
    Int.ofNat 1097720386664, Int.ofNat 477232907639, Int.negSucc 330164839024, Int.negSucc 78044615579, Int.ofNat 99032855277, Int.negSucc 28474981519, Int.negSucc 19833852577, Int.ofNat 25456359447,
    Int.negSucc 4709049933, Int.negSucc 4562438782, Int.ofNat 6304423399, Int.negSucc 2703370586, Int.negSucc 46220765, Int.ofNat 958411501, Int.negSucc 338327205, Int.ofNat 526730858,
    Int.negSucc 2214000, Int.ofNat 101929360, Int.ofNat 11774784, Int.ofNat 11051383, Int.ofNat 1770569, Int.ofNat 737216, Int.ofNat 121346, Int.ofNat 30912,
    Int.ofNat 4628, Int.ofNat 810, Int.ofNat 102, Int.ofNat 11, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 64053855300505895965986, Int.ofNat 130680231965646944883639, Int.negSucc 130724905627773247207542, Int.ofNat 114226697970694428840291, Int.negSucc 77508499874439257228683, Int.ofNat 33022560940840600652065, Int.ofNat 1079338008480199331346, Int.negSucc 15397973916866708889088,
    Int.ofNat 13728806628846770126818, Int.negSucc 6216138248541347939742, Int.ofNat 490245989391790041271, Int.ofNat 1513636759219581424465, Int.negSucc 1297798634717196935965, Int.ofNat 617351811802695398577, Int.negSucc 198083596076904863172, Int.ofNat 44341362441242362153,
    Int.negSucc 5753306298200765116, Int.negSucc 662773079922043977, Int.ofNat 430152980129499151, Int.ofNat 104648872357505998, Int.negSucc 51411359203786364, Int.negSucc 37672803409485940, Int.ofNat 4406953316130952, Int.ofNat 10999316442998713,
    Int.ofNat 1975917594974065, Int.negSucc 2620670613901347, Int.negSucc 1435866233185232, Int.ofNat 520385160327201, Int.ofNat 383852805553588, Int.ofNat 105907601096785, Int.ofNat 23099458373361, Int.negSucc 267188265656928,
    Int.ofNat 22745838663293, Int.ofNat 123813919295723, Int.negSucc 159269017581827, Int.ofNat 47752864546971, Int.ofNat 211960610755555, Int.negSucc 92929407439385, Int.negSucc 172737799964441, Int.ofNat 57273290426806,
    Int.ofNat 100995380059468, Int.negSucc 18910612761382, Int.negSucc 44602066311925, Int.ofNat 1952101066185, Int.ofNat 15116219834061, Int.ofNat 1624901631985, Int.negSucc 3863526222533, Int.negSucc 1301769536083,
    Int.ofNat 770706200026, Int.ofNat 724096271450, Int.negSucc 286226505319, Int.negSucc 316696922459, Int.ofNat 253521974280, Int.negSucc 4620966380, Int.negSucc 120202160795, Int.ofNat 94759745823,
    Int.negSucc 16523055031, Int.negSucc 23209559345, Int.ofNat 25954059373, Int.negSucc 12593386505, Int.ofNat 1945695641, Int.ofNat 2180022747, Int.negSucc 1851387719, Int.ofNat 1470506140,
    Int.negSucc 451664419, Int.ofNat 266215770, Int.negSucc 44702991, Int.ofNat 25449306, Int.negSucc 2265530, Int.ofNat 1469797, Int.negSucc 58770, Int.ofNat 53583,
    Int.negSucc 592, Int.ofNat 1240, Int.ofNat 2, Int.ofNat 16, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 72799290770964832146128, Int.negSucc 136786346833966398596467, Int.ofNat 109256488589990004725441, Int.negSucc 64539526320513834707763, Int.ofNat 13735484128609863554249, Int.ofNat 25315818575253037222937, Int.negSucc 40213469883752271485027, Int.ofNat 32859277893089508773372,
    Int.negSucc 16017371133162193007875, Int.ofNat 2254678331726393391784, Int.ofNat 3612486087573039138418, Int.negSucc 3703916442850676587053, Int.ofNat 1967925481442069786985, Int.negSucc 666326921381549424178, Int.ofNat 140902509676429072516, Int.negSucc 15303398133885914863,
    Int.negSucc 1146411167135526092, Int.ofNat 1455901948980320177, Int.negSucc 234753995476117367, Int.negSucc 250185084738186266, Int.ofNat 30079570839424243, Int.ofNat 64565599092708904, Int.ofNat 6963402026011183, Int.negSucc 15859213019219227,
    Int.negSucc 6139428893266243, Int.ofNat 2450068922902787, Int.ofNat 2555737346827923, Int.ofNat 392539181686671, Int.negSucc 844295829554457, Int.negSucc 289404796549168, Int.ofNat 189731325413622, Int.negSucc 70073169046319,
    Int.ofNat 84623072693726, Int.ofNat 56854803451619, Int.negSucc 192865498955385, Int.ofNat 80539842506917, Int.ofNat 203171183242998, Int.negSucc 120352501617828, Int.negSucc 155111291705870, Int.ofNat 78656710416586,
    Int.ofNat 90505005130578, Int.negSucc 32144412420220, Int.negSucc 41068953021814, Int.ofNat 8880263762170, Int.ofNat 14713332346891, Int.negSucc 1929970773744, Int.negSucc 4176851368044, Int.ofNat 838191290446,
    Int.ofNat 809864493323, Int.negSucc 732651896095, Int.ofNat 220569906725, Int.ofNat 394276580207, Int.negSucc 463427760813, Int.ofNat 38834152833, Int.ofNat 230467534064, Int.negSucc 176348995817,
    Int.ofNat 29850983607, Int.ofNat 50476323025, Int.negSucc 48707411581, Int.ofNat 21637476007, Int.negSucc 2401521402, Int.negSucc 4013880029, Int.ofNat 4361649202, Int.negSucc 2142704867,
    Int.ofNat 1132898616, Int.negSucc 317214955, Int.ofNat 132403395, Int.negSucc 23789442, Int.ofNat 8891953, Int.negSucc 1024850, Int.ofNat 370160, Int.negSucc 26511,
    Int.ofNat 9768, Int.negSucc 421, Int.ofNat 161, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2
]
]

private def st_LHB_cc0_p1 : List (List Int) := [
  [
    Int.ofNat 8486978017913871335766, Int.negSucc 22885945302488911860060, Int.ofNat 37633855446971774202969, Int.negSucc 53214364925577335737471, Int.ofNat 60125168527485480868150, Int.negSucc 53014898947743514906439, Int.ofNat 34597556069088757171194, Int.negSucc 13780221008677279289943,
    Int.negSucc 860274501243840317004, Int.ofNat 6418360310788589847634, Int.negSucc 5618678687721348264007, Int.ofNat 2878188830405360193798, Int.negSucc 899862934893134287650, Int.ofNat 124072563024750633742, Int.ofNat 18069671208152164888, Int.negSucc 8925589388386206131,
    Int.ofNat 1634828356728760209, Int.negSucc 867593567707346418, Int.negSucc 121584355486352796, Int.ofNat 311746423113728765, Int.ofNat 47355105856950679, Int.negSucc 77573607734696044, Int.negSucc 26431703457219885, Int.ofNat 14919098184384318,
    Int.ofNat 11388962417750999, Int.negSucc 1207012545152347, Int.negSucc 3627027150748032, Int.negSucc 675528686186690, Int.ofNat 614480216443591, Int.ofNat 634405821134838, Int.ofNat 67075162608538, Int.negSucc 390170826648083,
    Int.ofNat 1143419739171, Int.ofNat 75083458891345, Int.negSucc 128447743837744, Int.ofNat 137312095343018, Int.ofNat 167630589524506, Int.negSucc 167986129013902, Int.negSucc 138284632393365, Int.ofNat 103447987297283,
    Int.ofNat 84482990419702, Int.negSucc 40926842963922, Int.negSucc 39616799132999, Int.ofNat 9961491066170, Int.ofNat 14388101477179, Int.negSucc 361795216925, Int.negSucc 4004888751105, Int.negSucc 1225479693402,
    Int.ofNat 950727156315, Int.ofNat 1023206031104, Int.negSucc 487123627841, Int.negSucc 528488611165, Int.ofNat 473771582214, Int.ofNat 11763763334, Int.negSucc 243941828053, Int.ofNat 168842395503,
    Int.negSucc 15298807840, Int.negSucc 53709016830, Int.ofNat 48525678814, Int.negSucc 20239487067, Int.ofNat 1161924849, Int.ofNat 4992129724, Int.negSucc 3889857528, Int.ofNat 2460073037,
    Int.negSucc 858251239, Int.ofNat 381476251, Int.negSucc 83209796, Int.ofNat 31433138, Int.negSucc 4405548, Int.ofNat 1552584, Int.negSucc 135359, Int.ofNat 47776,
    Int.negSucc 2439, Int.ofNat 913, Int.negSucc 25, Int.ofNat 10, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 52613635488058022848489, Int.ofNat 102258090141452542965072, Int.negSucc 91472480872294872620520, Int.ofNat 70234256037611739211241, Int.negSucc 40601016464831042418160, Int.ofNat 10697159718620087743176, Int.ofNat 10073448901183168335875, Int.negSucc 17434971261552093335018,
    Int.ofNat 14311285458126859894063, Int.negSucc 7358255402739817315155, Int.ofNat 1898172875148658237003, Int.ofNat 443936580296847890207, Int.negSucc 690272149836660503982, Int.ofNat 319065949553029004166, Int.negSucc 67215673118731794553, Int.ofNat 1798417742178970007,
    Int.negSucc 450739211738127168, Int.ofNat 996078090453380913, Int.ofNat 419827212101973905, Int.negSucc 261089392993267708, Int.negSucc 156557737198135762, Int.ofNat 53760650174003114, Int.ofNat 50313065459988145, Int.negSucc 5861760180859806,
    Int.negSucc 14705166005094638, Int.negSucc 2030693136109585, Int.ofNat 3771707034396059, Int.ofNat 1797014159956869, Int.negSucc 791405892182824, Int.negSucc 595400251793457, Int.negSucc 15358952816510, Int.ofNat 1963611061607,
    Int.ofNat 208957462433582, Int.negSucc 8881380893460, Int.negSucc 197177425963269, Int.ofNat 153486115248227, Int.ofNat 147118660843499, Int.negSucc 181933042411669, Int.negSucc 102277672064774, Int.ofNat 119025920372344,
    Int.ofNat 62024586517469, Int.negSucc 52691788093700, Int.negSucc 30495798666553, Int.ofNat 16724613784217, Int.ofNat 11888153829619, Int.negSucc 3817918884168, Int.negSucc 3710617713821, Int.ofNat 716543779544,
    Int.ofNat 980848624027, Int.negSucc 310725393287, Int.negSucc 153907137611, Int.ofNat 232179985544, Int.negSucc 149268317392, Int.negSucc 48927691328, Int.ofNat 133922515970, Int.negSucc 71236302698,
    Int.negSucc 5120752487, Int.ofNat 35338772718, Int.negSucc 24800867481, Int.ofNat 7891177012, Int.ofNat 1102906126, Int.negSucc 2806986017, Int.ofNat 2486590585, Int.negSucc 928033699,
    Int.ofNat 524287166, Int.negSucc 99126067, Int.ofNat 52810160, Int.negSucc 4460982, Int.ofNat 3042930, Int.negSucc 33494, Int.ofNat 105016, Int.ofNat 4611,
    Int.ofNat 2124, Int.ofNat 189, Int.ofNat 21, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 22948243732571367536236, Int.negSucc 40091085176777970029023, Int.ofNat 23199770630907389234922, Int.ofNat 1389333147746972189233, Int.negSucc 25473177057533565260721, Int.ofNat 39122733837964204573230, Int.negSucc 37528352524997274023023, Int.ofNat 24637519112067724689986,
    Int.negSucc 9590805597518599261252, Int.negSucc 321412618434869830679, Int.ofNat 3551173934058150294460, Int.negSucc 2787545943782368007612, Int.ofNat 1203558677728876321047, Int.negSucc 280389153590993403498, Int.ofNat 16442205562645719167, Int.ofNat 523788582361038034,
    Int.ofNat 4897572292174839026, Int.negSucc 609495494535551224, Int.negSucc 1086765403570551031, Int.ofNat 48476892287396813, Int.ofNat 260902014347306765, Int.ofNat 19695672087589019, Int.negSucc 63750125561669415, Int.negSucc 14229993367211423,
    Int.ofNat 14559481360399725, Int.ofNat 6200288754625503, Int.negSucc 2570040264648763, Int.negSucc 2249092877555766, Int.ofNat 18168240503018, Int.ofNat 909252915289514, Int.ofNat 142936328339517, Int.negSucc 390696142220076,
    Int.ofNat 21518401024319, Int.ofNat 13719853873648, Int.negSucc 69622918839440, Int.ofNat 206195665708644, Int.ofNat 63533509247858, Int.negSucc 227916384068654, Int.negSucc 54844841805188, Int.ofNat 147200893783987,
    Int.ofNat 41244682890518, Int.negSucc 67300534755803, Int.negSucc 24096961951363, Int.ofNat 23394220307641, Int.ofNat 10821388621828, Int.negSucc 6688868922462, Int.negSucc 3695210629023, Int.ofNat 1950040901858,
    Int.ofNat 777848431278, Int.negSucc 682975574950, Int.ofNat 129778895921, Int.ofNat 134597245378, Int.negSucc 207274091037, Int.ofNat 80897370915, Int.ofNat 46196356598, Int.negSucc 62424298734,
    Int.ofNat 28139483086, Int.ofNat 3713161052, Int.negSucc 11119361405, Int.ofNat 7066989911, Int.negSucc 2252755797, Int.ofNat 150865303, Int.ofNat 943734322, Int.negSucc 356222259,
    Int.ofNat 347145379, Int.negSucc 71194677, Int.ofNat 47829884, Int.negSucc 6641086, Int.ofNat 3555763, Int.negSucc 365591, Int.ofNat 156280, Int.negSucc 12877,
    Int.ofNat 4168, Int.negSucc 298, Int.ofNat 64, Int.negSucc 4, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 17563011016878680142542, Int.negSucc 37493112460642608921811, Int.ofNat 43397891168118465284951, Int.negSucc 49092456296209743454972, Int.ofNat 49243564015637703776754, Int.negSucc 40386918841889740750051, Int.ofNat 24370848573454932158181, Int.negSucc 7705437574828603343304,
    Int.negSucc 3244905237296551781783, Int.ofNat 6609330720546721751824, Int.negSucc 5025695648235585160246, Int.ofNat 2313412541899382282558, Int.negSucc 611939642924401362008, Int.ofNat 55222818471038628934, Int.negSucc 1458682902586956528, Int.ofNat 14705833584220986207,
    Int.negSucc 4755086336616509073, Int.negSucc 2813493475073547591, Int.ofNat 1267004008202656921, Int.ofNat 568714918214945610, Int.negSucc 258009105792484367, Int.negSucc 141758051555220516, Int.ofNat 45562931581820590, Int.ofNat 38969102944744769,
    Int.negSucc 5834341123800162, Int.negSucc 10785196266804599, Int.negSucc 23042492048019, Int.ofNat 2837177221539906, Int.ofNat 371747194400720, Int.negSucc 523072334471832, Int.negSucc 369475063000876, Int.ofNat 6421948490211,
    Int.ofNat 303958820019775, Int.negSucc 84130546528500, Int.negSucc 151359581254705, Int.ofNat 211164450172663, Int.ofNat 45909178823145, Int.negSucc 212910584942042, Int.negSucc 16000164470278, Int.ofNat 135700802742560,
    Int.ofNat 13143559870570, Int.negSucc 61003971339546, Int.negSucc 9476429283513, Int.ofNat 19328980440863, Int.ofNat 4294830757840, Int.negSucc 3253337737002, Int.negSucc 1186394851979, Int.negSucc 992544689391,
    Int.ofNat 435189173222, Int.ofNat 1298196664223, Int.negSucc 610425797461, Int.negSucc 599895206142, Int.ofNat 583526040432, Int.negSucc 30046901544, Int.negSucc 236363335742, Int.ofNat 170832815947,
    Int.negSucc 24524597908, Int.negSucc 42702336395, Int.ofNat 40869917139, Int.negSucc 17948135416, Int.ofNat 1972043450, Int.ofNat 3690400176, Int.negSucc 2952103604, Int.ofNat 1938458064,
    Int.negSucc 694833860, Int.ofNat 301512690, Int.negSucc 72436403, Int.ofNat 24536694, Int.negSucc 4291837, Int.ofNat 1178146, Int.negSucc 156834, Int.ofNat 34609,
    Int.negSucc 3644, Int.ofNat 618, Int.negSucc 54, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 23209345730915767598143, Int.ofNat 45263602199686430605340, Int.negSucc 41301280879545781882599, Int.ofNat 33581339432473891913442, Int.negSucc 22066993669176660987609, Int.ofNat 8822890616053801446990, Int.ofNat 2398879058818215018928, Int.negSucc 8394317347036554112689,
    Int.ofNat 8716488820498924395039, Int.negSucc 5710113843193644406872, Int.ofNat 2421391913062310566163, Int.negSucc 524550403947992495555, Int.negSucc 33866613219302906068, Int.ofNat 24418347922181040744, Int.ofNat 24705404237456898584, Int.negSucc 11678620830187620047,
    Int.negSucc 5751217888004077897, Int.ofNat 4451724204691958127, Int.ofNat 718850698278887334, Int.negSucc 1118779133521806427, Int.negSucc 91339218827313415, Int.ofNat 246985109671943911, Int.ofNat 27852983831494355, Int.negSucc 53871648599276457,
    Int.negSucc 11504214599264876, Int.ofNat 11317884722560339, Int.ofNat 4478960652753214, Int.negSucc 2268001399162202, Int.negSucc 1564592725703711, Int.ofNat 587941367493356, Int.ofNat 339491985358525, Int.negSucc 164306533106777,
    Int.negSucc 3094988950406, Int.negSucc 111527377481796, Int.ofNat 38431197380458, Int.ofNat 255370154972788, Int.negSucc 81065657370652, Int.negSucc 246156937323502, Int.ofNat 54957049924785, Int.ofNat 160175034519506,
    Int.negSucc 15977510424998, Int.negSucc 78331326796019, Int.negSucc 2921593626318, Int.ofNat 30704496131333, Int.ofNat 5952535658247, Int.negSucc 10742551065723, Int.negSucc 3791456239808, Int.ofNat 4301342052009,
    Int.ofNat 1396907442894, Int.negSucc 2243299041419, Int.ofNat 132551294530, Int.ofNat 992437082071, Int.negSucc 632125825907, Int.negSucc 84413492883, Int.ofNat 347016171307, Int.negSucc 197537829000,
    Int.ofNat 4830637915, Int.ofNat 70070827844, Int.negSucc 53600151229, Int.ofNat 18942818028, Int.ofNat 717080224, Int.negSucc 5197970085, Int.ofNat 4481047985, Int.negSucc 2046738645,
    Int.ofNat 940749558, Int.negSucc 270079517, Int.ofNat 92213119, Int.negSucc 18874211, Int.ofNat 5121299, Int.negSucc 782118, Int.ofNat 170256, Int.negSucc 19976,
    Int.ofNat 3400, Int.negSucc 315, Int.ofNat 39, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 6552830399201197492139, Int.negSucc 11307553806810781808427, Int.ofNat 6081482974406030785918, Int.ofNat 1595481587517320594442, Int.negSucc 9364819805683720484150, Int.ofNat 14187877163481322232479, Int.negSucc 14244831423100949195318, Int.ofNat 10297536715828701363565,
    Int.negSucc 5065665915109391548051, Int.ofNat 1161191250581949408772, Int.ofNat 495533425217908457183, Int.negSucc 587974800687123307056, Int.ofNat 224760866649836942732, Int.negSucc 13436347609345926795, Int.negSucc 9016196523368597379, Int.negSucc 11618015559332932484,
    Int.ofNat 9587216094083837237, Int.ofNat 712694675820046831, Int.negSucc 2835098032512890757, Int.ofNat 335662513964655577, Int.ofNat 645999663742015452, Int.negSucc 136594751441611813, Int.negSucc 140914979832819426, Int.ofNat 30959518035418604,
    Int.ofNat 33306975880547272, Int.negSucc 5148190550846308, Int.negSucc 8144000862252884, Int.ofNat 328929327332670, Int.ofNat 2066967364063208, Int.ofNat 298261931308827, Int.negSucc 778789151523214, Int.negSucc 147395603001397,
    Int.ofNat 351079985471191, Int.negSucc 59084291300536, Int.negSucc 32393428963374, Int.ofNat 162141105644419, Int.negSucc 116473942269928, Int.negSucc 161946142376403, Int.ofNat 111007996494269, Int.ofNat 109149963048228,
    Int.negSucc 58927567056083, Int.negSucc 54443250195914, Int.ofNat 22750129782466, Int.ofNat 20304018117665, Int.negSucc 7989978991882, Int.negSucc 4925139892540, Int.ofNat 3395137537398, Int.negSucc 365186089156,
    Int.negSucc 1474888358971, Int.ofNat 1511873257454, Int.ofNat 118105711375, Int.negSucc 1050802786302, Int.ofNat 506930886623, Int.ofNat 222585477601, Int.negSucc 359492211625, Int.ofNat 148923560385,
    Int.ofNat 34052550011, Int.negSucc 74855211595, Int.ofNat 44615349868, Int.negSucc 11674175050, Int.negSucc 3220708577, Int.ofNat 5954748052, Int.negSucc 3454762736, Int.ofNat 1810588942,
    Int.negSucc 572314434, Int.ofNat 212212891, Int.negSucc 44974198, Int.ofNat 13200931, Int.negSucc 1947431, Int.ofNat 465253, Int.negSucc 47282, Int.ofNat 9012,
    Int.negSucc 581, Int.ofNat 78, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 5771499658833586263944, Int.negSucc 12353291749891952269767, Int.ofNat 14489899698558318455752, Int.negSucc 16855452099487425448939, Int.ofNat 17589299620997853548433, Int.negSucc 15182206207497183241035, Int.ofNat 9915718916908004607935, Int.negSucc 3951689283554248980098,
    Int.negSucc 285468049880832206653, Int.ofNat 1854852923862621185838, Int.negSucc 1541531876079040563564, Int.ofNat 713592106885686437216, Int.negSucc 189252125596503324764, Int.ofNat 36449756354423792554, Int.negSucc 25474921239146449569, Int.ofNat 15475591123933967781,
    Int.ofNat 1258883315881283292, Int.negSucc 5501760492885781885, Int.ofNat 1157097194852620251, Int.ofNat 1305671490877015700, Int.negSucc 569859699290320949, Int.negSucc 240659984295587203, Int.ofNat 164465565419332216, Int.ofNat 44309172736565130,
    Int.negSucc 39278412881555714, Int.negSucc 10269183931781321, Int.ofNat 9191545065216709, Int.ofNat 2712796568688057, Int.negSucc 2152853791095381, Int.negSucc 763879156605456, Int.ofNat 340302613119944, Int.ofNat 379320050815332,
    Int.negSucc 25481480725225, Int.negSucc 308082491866046, Int.ofNat 129249833478649, Int.ofNat 244903701754467, Int.negSucc 189765809162352, Int.negSucc 171780993042326, Int.ofNat 139567874476296, Int.ofNat 102831399254056,
    Int.negSucc 64395749066326, Int.negSucc 50340105541651, Int.ofNat 17980508228765, Int.ofNat 19630069421715, Int.negSucc 487298739768, Int.negSucc 6279877978195, Int.negSucc 3060440311390, Int.ofNat 2289482496715,
    Int.ofNat 2298710652507, Int.negSucc 1515774035272, Int.negSucc 828851849716, Int.ofNat 1020421137899, Int.negSucc 126557550263, Int.negSucc 351140901838, Int.ofNat 267228808951, Int.negSucc 40599925469,
    Int.negSucc 63539017011, Int.ofNat 58691111964, Int.negSucc 23064574288, Int.ofNat 452630045, Int.ofNat 5693403714, Int.negSucc 3887030814, Int.ofNat 2195973910, Int.negSucc 620304585,
    Int.ofNat 246583039, Int.negSucc 29616165, Int.ofNat 11071694, Int.ofNat 836051, Int.negSucc 9861, Int.ofNat 146365, Int.negSucc 21236, Int.ofNat 6566,
    Int.negSucc 898, Int.ofNat 148, Int.negSucc 18, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 6560241873032480997197, Int.ofNat 13083279923449049069607, Int.negSucc 12828992645710600451094, Int.ofNat 11885723776088650029991, Int.negSucc 9636186679875145197699, Int.ofNat 5977636215496779871278, Int.negSucc 1829892750468750184074, Int.negSucc 1319869404806087743644,
    Int.ofNat 2556390866604776161612, Int.negSucc 2173158954469029954843, Int.ofNat 1197310415123018805538, Int.negSucc 453717645250545804359, Int.ofNat 135416672082365586412, Int.negSucc 51383567259727421958, Int.ofNat 20284339696245619521, Int.ofNat 2862478355835336787,
    Int.negSucc 8448386872128694600, Int.ofNat 1971367525176972048, Int.ofNat 2307963609784502879, Int.negSucc 1299900694044793191, Int.negSucc 360751987794107875, Int.ofNat 434010622857760965, Int.ofNat 19155821168235965, Int.negSucc 109111579714079550,
    Int.ofNat 6309655114849469, Int.ofNat 24850965770980834, Int.negSucc 2427360445017473, Int.negSucc 6051003309227084, Int.ofNat 820746811173865, Int.ofNat 1673884872861101, Int.negSucc 446368385683936, Int.negSucc 435787577228912,
    Int.ofNat 103836576702253, Int.ofNat 83944773314200, Int.ofNat 200725635561065, Int.ofNat 394351379245, Int.negSucc 295037146008467, Int.negSucc 28995186213945, Int.ofNat 223764179341204, Int.ofNat 37814160296389,
    Int.negSucc 118061636423915, Int.negSucc 30331879206107, Int.ofNat 48091468364893, Int.ofNat 17708805864456, Int.negSucc 16859101236169, Int.negSucc 8111578730877, Int.ofNat 6319374617213, Int.ofNat 2753223697819,
    Int.negSucc 2973061940775, Int.negSucc 229432740477, Int.ofNat 1302899113410, Int.negSucc 551295069913, Int.negSucc 260036794855, Int.ofNat 377864028845, Int.negSucc 116832162207, Int.negSucc 62838719415,
    Int.ofNat 78824354307, Int.negSucc 30092621934, Int.negSucc 2566708370, Int.ofNat 9184529959, Int.negSucc 5236756717, Int.ofNat 2044525449, Int.ofNat 47138613, Int.negSucc 139377982,
    Int.ofNat 198820979, Int.negSucc 63067479, Int.ofNat 28688728, Int.negSucc 6587506, Int.ofNat 1917501, Int.negSucc 348870, Int.ofNat 71680, Int.negSucc 10601,
    Int.ofNat 1580, Int.negSucc 190, Int.ofNat 19, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LHB_cc0_p2 : List (List Int) := [
  [
    Int.ofNat 2417661645362706640848, Int.negSucc 4570153558516055754384, Int.ofNat 3766108285547736831118, Int.negSucc 2421827618081303343099, Int.ofNat 655834067712325986859, Int.ofNat 1145099517812243566737, Int.negSucc 2392929074928356834234, Int.ofNat 2676463665269697905251,
    Int.negSucc 2106561808703111932746, Int.ofNat 1219174219798445873691, Int.negSucc 523446749617466550093, Int.ofNat 178342290415656385054, Int.negSucc 60824267361418488865, Int.ofNat 18092456448731112540, Int.ofNat 5535087036148696690, Int.negSucc 10026583922105712302,
    Int.ofNat 1926093031584471769, Int.ofNat 3537193503870638899, Int.negSucc 2104194875368657337, Int.negSucc 556810085218409040, Int.ofNat 853857365555468199, Int.negSucc 49167004186749729, Int.negSucc 229513410077104901, Int.ofNat 55469171506592987,
    Int.ofNat 48392462157947498, Int.negSucc 19430183580497339, Int.negSucc 8966796894177039, Int.ofNat 5309056853242485, Int.ofNat 1795539697248189, Int.negSucc 1702685996902744, Int.negSucc 591849546425810, Int.ofNat 809565870089440,
    Int.ofNat 201312307155084, Int.negSucc 347806574141425, Int.ofNat 64629637766564, Int.ofNat 60846145528444, Int.negSucc 172985269135775, Int.ofNat 37021877510083, Int.ofNat 148837059173444, Int.negSucc 35147676125450,
    Int.negSucc 82839405122835, Int.ofNat 16951877271685, Int.ofNat 33140932877390, Int.negSucc 7638693657196, Int.negSucc 9061532796499, Int.ofNat 4418432605831, Int.ofNat 482808198467, Int.negSucc 2529783476445,
    Int.ofNat 1608243924159, Int.ofNat 839919061251, Int.negSucc 1378729393070, Int.ofNat 154885844511, Int.ofNat 567561203121, Int.negSucc 333053372808, Int.negSucc 42187542796, Int.ofNat 142387327763,
    Int.negSucc 67135105789, Int.negSucc 2614238395, Int.ofNat 20937126492, Int.negSucc 13232782518, Int.ofNat 4041691090, Int.ofNat 841682119, Int.negSucc 1111774903, Int.ofNat 870885044,
    Int.negSucc 329134775, Int.ofNat 132330924, Int.negSucc 34388305, Int.ofNat 9569516, Int.negSucc 1898769, Int.ofNat 387786, Int.negSucc 60839, Int.ofNat 9236,
    Int.negSucc 1152, Int.ofNat 128, Int.negSucc 13, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 624994758340164377150, Int.negSucc 1418800240352816811704, Int.ofNat 1890997824977628440917, Int.negSucc 2526198787999787723252, Int.ofNat 3043767200059349550708, Int.negSucc 3123929469659277943511, Int.ofNat 2629445187076871545993, Int.negSucc 1744488276009612416647,
    Int.ofNat 856484444901359811954, Int.negSucc 269881137989474816106, Int.ofNat 27369694463265757842, Int.ofNat 18049895106087337532, Int.negSucc 14153725121240850478, Int.ofNat 13365229031984010466, Int.negSucc 9811687855446093674, Int.ofNat 666088639724547927,
    Int.ofNat 4546026771031475510, Int.negSucc 2485714559781506154, Int.negSucc 917975364994093280, Int.ofNat 1332860437235784872, Int.negSucc 117227542798245653, Int.negSucc 407027228714350029, Int.ofNat 141564151422933650, Int.ofNat 83144637618614823,
    Int.negSucc 54002904992878326, Int.negSucc 10774722239791837, Int.ofNat 14595385275504077, Int.negSucc 195754453685790, Int.negSucc 3391585586256100, Int.ofNat 661402165719136, Int.ofNat 929900736792845, Int.negSucc 197256695101796,
    Int.negSucc 525447810770133, Int.ofNat 89240289711121, Int.ofNat 439306855752306, Int.negSucc 123478211216633, Int.negSucc 332584543488239, Int.ofNat 104218959616796, Int.ofNat 204191492281458, Int.negSucc 48082720598830,
    Int.negSucc 99686087768665, Int.ofNat 8101644629019, Int.ofNat 38248000109091, Int.ofNat 6282412330934, Int.negSucc 11549339480460, Int.negSucc 7352530570026, Int.ofNat 3362453420686, Int.ofNat 4785908003631,
    Int.negSucc 1810549101289, Int.negSucc 2159022783301, Int.ofNat 1366314774772, Int.ofNat 454953807709, Int.negSucc 734963880652, Int.ofNat 174374773424, Int.ofNat 181355171872, Int.negSucc 160827408286,
    Int.ofNat 36693375921, Int.ofNat 27930594726, Int.negSucc 29523625130, Int.ofNat 12349486590, Int.negSucc 588668297, Int.negSucc 2037533526, Int.ofNat 1996930714, Int.negSucc 885032103,
    Int.ofNat 377471545, Int.negSucc 106958326, Int.ofNat 30959081, Int.negSucc 6472061, Int.ofNat 1363055, Int.negSucc 219251, Int.ofNat 33851, Int.negSucc 4200,
    Int.ofNat 464, Int.negSucc 44, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 1314176780741017535079, Int.ofNat 2674059053604904090161, Int.negSucc 2784630908801785379199, Int.ofNat 2851239942844397287400, Int.negSucc 2683540613533483083831, Int.ofNat 2144314598584009099135, Int.negSucc 1316982111629429208088, Int.ofNat 493611052685645173306,
    Int.ofNat 43467913565312332592, Int.negSucc 224980563748102773664, Int.ofNat 185468317737659519407, Int.negSucc 96056532682982132270, Int.ofNat 38570547255569204641, Int.negSucc 12449411287118652011, Int.negSucc 205548321358642041, Int.ofNat 4509186770514505102,
    Int.negSucc 2044208007996310116, Int.negSucc 1398235904063385766, Int.ofNat 1659960390802960393, Int.negSucc 89308515120828575, Int.negSucc 625033670608558313, Int.ofNat 239842805737225442, Int.ofNat 136124416065258140, Int.negSucc 108048936867477367,
    Int.negSucc 12674463388317358, Int.ofNat 30501925304341631, Int.negSucc 3539532371490832, Int.negSucc 6193977342042442, Int.ofNat 2726994658559827, Int.ofNat 641287093169113, Int.negSucc 1267154550261029, Int.ofNat 120167934076831,
    Int.ofNat 471835468870992, Int.ofNat 123275492080547, Int.negSucc 108725109439849, Int.negSucc 322189411520579, Int.negSucc 35510114945585, Int.ofNat 297286759651047, Int.ofNat 71265991016966, Int.negSucc 177618269291612,
    Int.negSucc 58096614051140, Int.ofNat 79985078620820, Int.ofNat 33961321575032, Int.negSucc 30541784061586, Int.negSucc 15916105904194, Int.ofNat 11939720190599, Int.ofNat 5928606356814, Int.negSucc 5606304565226,
    Int.negSucc 1184795908488, Int.ofNat 2674550282267, Int.negSucc 549192278740, Int.negSucc 881636670734, Int.ofNat 651745974847, Int.ofNat 20986267677, Int.negSucc 253867152654, Int.ofNat 137843219886,
    Int.ofNat 2970920578, Int.negSucc 44450728863, Int.ofNat 27817358001, Int.negSucc 6813846570, Int.negSucc 1632123871, Int.ofNat 3221897129, Int.negSucc 1705636356, Int.ofNat 799215722,
    Int.negSucc 238721098, Int.ofNat 71988877, Int.negSucc 14894843, Int.ofNat 3132489, Int.negSucc 456887, Int.ofNat 63062, Int.negSucc 5400, Int.ofNat 202,
    Int.ofNat 49, Int.negSucc 15, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 791481513981932023111, Int.negSucc 1573022411788924416049, Int.ofNat 1532785714246115696545, Int.negSucc 1415329251198991831634, Int.ofNat 1144720467812198673526, Int.negSucc 699240718339952930816, Int.ofNat 187499582994423917999, Int.ofNat 203553158782539811476,
    Int.negSucc 356820928434515466297, Int.ofNat 307762560850128315560, Int.negSucc 181882831324971131381, Int.ofNat 78564472259786939411, Int.negSucc 23934520567722341436, Int.ofNat 2506823343964251531, Int.ofNat 2703602461398990270, Int.negSucc 851032405920820065,
    Int.negSucc 1719009636270221903, Int.ofNat 1588837705653999188, Int.ofNat 89870646280301613, Int.negSucc 810768683472039878, Int.ofNat 293427554068944983, Int.ofNat 213749306409445860, Int.negSucc 173508057004505443, Int.negSucc 19922277810342199,
    Int.ofNat 55656497252815383, Int.negSucc 7624652081809673, Int.negSucc 11279937780421248, Int.ofNat 4470456484779701, Int.ofNat 697807429253917, Int.negSucc 1806165085054408, Int.ofNat 888868291595150, Int.ofNat 812053685507178,
    Int.negSucc 671346013281746, Int.negSucc 263951797102269, Int.ofNat 261891816794506, Int.negSucc 46885021465830, Int.negSucc 36460092404782, Int.ofNat 130544169421906, Int.negSucc 23218040453060, Int.negSucc 94958721249794,
    Int.ofNat 21654894765876, Int.ofNat 43191856441124, Int.negSucc 13430279154372, Int.negSucc 12532363960371, Int.ofNat 8531650801043, Int.ofNat 404965993393, Int.negSucc 4967521899688, Int.ofNat 2726705301551,
    Int.ofNat 1927455638885, Int.negSucc 2399167290157, Int.negSucc 67798526214, Int.ofNat 1141596310325, Int.negSucc 461992611902, Int.negSucc 220930808711, Int.ofNat 278151966778, Int.negSucc 76017607596,
    Int.negSucc 41748637923, Int.ofNat 47450393082, Int.negSucc 19407286680, Int.ofNat 1268114391, Int.ofNat 4188557828, Int.negSucc 2780213110, Int.ofNat 1427069568, Int.negSucc 427674816,
    Int.ofNat 127962637, Int.negSucc 21951768, Int.ofNat 3680619, Int.negSucc 43693, Int.negSucc 91217, Int.ofNat 38334, Int.negSucc 8798, Int.ofNat 1602,
    Int.negSucc 240, Int.ofNat 28, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 186017322422393663788, Int.ofNat 356208856954092796331, Int.negSucc 307501034450477608655, Int.ofNat 216737791573582674165, Int.negSucc 71714405965400949694, Int.negSucc 111650928051367654140, Int.ofNat 271968436099357457525, Int.negSucc 340173433465997079358,
    Int.ofNat 299548433309819757299, Int.negSucc 197486585216277774360, Int.ofNat 98419527323286240633, Int.negSucc 36011685442551044566, Int.ofNat 8338409758652873733, Int.negSucc 468190243108522553, Int.ofNat 486709250841788063, Int.negSucc 1612918212895774408,
    Int.ofNat 1083570298173645220, Int.ofNat 347532364870682232, Int.negSucc 848990191857750374, Int.ofNat 244566287759852877, Int.ofNat 298904534288629809, Int.negSucc 222264049381386240, Int.negSucc 40472873573288209, Int.ofNat 89573388943034490,
    Int.negSucc 10680074940253931, Int.negSucc 21558183419227099, Int.ofNat 6621209293369842, Int.ofNat 2270685841700774, Int.negSucc 1379468487193882, Int.ofNat 895445667855488, Int.ofNat 143473215112215, Int.negSucc 973866364920996,
    Int.negSucc 44780982572625, Int.ofNat 758926776764550, Int.negSucc 19921568171330, Int.negSucc 536698844940595, Int.ofNat 54424424791190, Int.ofNat 325518771024723, Int.negSucc 30589341534640, Int.negSucc 162046541254281,
    Int.negSucc 1026295008655, Int.ofNat 64563681351243, Int.ofNat 13968098849501, Int.negSucc 20441144865840, Int.negSucc 13288878719712, Int.ofNat 5968969492475, Int.ofNat 8511557190547, Int.negSucc 2875592589082,
    Int.negSucc 4011951618185, Int.ofNat 2111996801011, Int.ofNat 1097601163016, Int.negSucc 1214588603854, Int.ofNat 96179846952, Int.ofNat 383336520478, Int.negSucc 224318392743, Int.ofNat 2462636519,
    Int.ofNat 65835248215, Int.negSucc 41091635473, Int.ofNat 8759683550, Int.ofNat 4523957268, Int.negSucc 4396246338, Int.ofNat 2468016464, Int.negSucc 721422121, Int.ofNat 194712562,
    Int.negSucc 13236576, Int.negSucc 3975506, Int.ofNat 3752074, Int.negSucc 1195085, Int.ofNat 312582, Int.negSucc 63710, Int.ofNat 11050, Int.negSucc 1638,
    Int.ofNat 206, Int.negSucc 24, Int.ofNat 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 96527294371931619264, Int.ofNat 199428660470676860656, Int.negSucc 217318986201808374776, Int.ofNat 243732953597394063571, Int.negSucc 272217919639096698213, Int.ofNat 288462024412666327872, Int.negSucc 274143903026609145074, Int.ofNat 222485205466031879449,
    Int.negSucc 148568608006382055906, Int.ofNat 79200281985534312826, Int.negSucc 32643807936883717229, Int.ofNat 9980842029249098806, Int.negSucc 2385558187802445043, Int.ofNat 1109687480851565195, Int.negSucc 1081157231598850481, Int.ofNat 425432198615796537,
    Int.ofNat 502594563377852179, Int.negSucc 683493514812393792, Int.ofNat 101143037274748372, Int.ofNat 346371851368842057, Int.negSucc 217590270428804144, Int.negSucc 75012856569870931, Int.ofNat 119534952661938638, Int.negSucc 7455939706249973,
    Int.negSucc 38251928284028024, Int.ofNat 9657323121608325, Int.ofNat 7388430864941749, Int.negSucc 1820125420585002, Int.negSucc 550001578409730, Int.negSucc 1000472974633849, Int.negSucc 224640752227508, Int.ofNat 926879295779223,
    Int.ofNat 390173037247413, Int.negSucc 385924003774094, Int.negSucc 523513269074991, Int.ofNat 57152288719152, Int.ofNat 469510888190257, Int.ofNat 63606084210486, Int.negSucc 298041775733258, Int.negSucc 75801263733643,
    Int.ofNat 144987185150484, Int.ofNat 51725798950667, Int.negSucc 59039998802953, Int.negSucc 27067404811022, Int.ofNat 23240946646215, Int.ofNat 11293969515437, Int.negSucc 10333703552283, Int.negSucc 3072305334530,
    Int.ofNat 4835127034328, Int.negSucc 275191633665, Int.negSucc 1776647099214, Int.ofNat 849403509069, Int.ofNat 271337369482, Int.negSucc 429294589245, Int.ofNat 131572559199, Int.ofNat 64199289979,
    Int.negSucc 74626066997, Int.ofNat 26409061541, Int.ofNat 2281120356, Int.negSucc 6861813311, Int.ofNat 4451820464, Int.negSucc 1349252523, Int.ofNat 316369991, Int.ofNat 27858705,
    Int.negSucc 33508294, Int.ofNat 17505704, Int.negSucc 5322233, Int.ofNat 1364260, Int.negSucc 281615, Int.ofNat 49834, Int.negSucc 7571, Int.ofNat 993,
    Int.negSucc 114, Int.ofNat 10, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 125557398507971869546, Int.negSucc 250387549433393468468, Int.ofNat 247382116207596086878, Int.negSucc 239269804612115305069, Int.ofNat 221158486147735430210, Int.negSucc 188505849994622697620, Int.ofNat 142033798673177739029, Int.negSucc 90487598261456340836,
    Int.ofNat 46484368105789056826, Int.negSucc 18174410185264089088, Int.ofNat 5008707769375352474, Int.negSucc 1003399393032867412, Int.ofNat 431140772545177722, Int.negSucc 337882732491552620, Int.negSucc 50489951481293963, Int.ofNat 448450151855192448,
    Int.negSucc 390706277070750332, Int.negSucc 48588141576188473, Int.ofNat 314478965253838472, Int.negSucc 151429219043356989, Int.negSucc 107255282416186435, Int.ofNat 125173057768519301, Int.ofNat 6036228148182523, Int.negSucc 55379715440509024,
    Int.ofNat 10482086098819596, Int.ofNat 16882097468196254, Int.negSucc 4236592462111758, Int.negSucc 4336239868981209, Int.negSucc 514770998620381, Int.ofNat 1559047452208435, Int.ofNat 1556632657514066, Int.negSucc 812795686626064,
    Int.negSucc 1015664261746816, Int.ofNat 285001236340096, Int.ofNat 340225345174961, Int.ofNat 30931181568732, Int.ofNat 5897260261321, Int.negSucc 111932988391938, Int.negSucc 81655505316066, Int.ofNat 84746699838671,
    Int.ofNat 54920924242522, Int.negSucc 46814676418634, Int.negSucc 21152071064736, Int.ofNat 24053406713475, Int.ofNat 3184454219024, Int.negSucc 12007985848633, Int.ofNat 2999360993795, Int.ofNat 4915629527312,
    Int.negSucc 3460330152271, Int.negSucc 1020858146236, Int.ofNat 1941609615169, Int.negSucc 368116405593, Int.negSucc 569329000195, Int.ofNat 388864887411, Int.negSucc 5600977062, Int.negSucc 111638050582,
    Int.ofNat 62516849273, Int.negSucc 8127903106, Int.negSucc 9418183402, Int.ofNat 8095016069, Int.negSucc 2837347449, Int.ofNat 652608706, Int.ofNat 106042781, Int.negSucc 107524751,
    Int.ofNat 55068635, Int.negSucc 17353288, Int.ofNat 4581178, Int.negSucc 975159, Int.ofNat 177374, Int.negSucc 27600, Int.ofNat 3701, Int.negSucc 432,
    Int.ofNat 42, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 69669398492196234116, Int.ofNat 136725395286890095520, Int.negSucc 128792784745008612907, Int.ofNat 115156104219856167552, Int.negSucc 95441971468035765341, Int.ofNat 70646142537368810341, Int.negSucc 44406339370721042862, Int.ofNat 22066732426830135963,
    Int.negSucc 7543677857675118963, Int.ofNat 943021944709491342, Int.ofNat 659461640864411713, Int.negSucc 476120155588492022, Int.ofNat 221090759115477469, Int.negSucc 226157461065067570, Int.ofNat 266554002624932589, Int.negSucc 131272814960518804,
    Int.negSucc 116110567095806332, Int.ofNat 212469781251703167, Int.negSucc 61531096534289146, Int.negSucc 112845259240940710, Int.ofNat 97174575519786976, Int.ofNat 24815461151541189, Int.negSucc 61564214205985433, Int.ofNat 5145548992575428,
    Int.ofNat 27422479601120834, Int.negSucc 6375922511783925, Int.negSucc 10638756069958102, Int.ofNat 2320437680005220, Int.ofNat 4467938886472891, Int.ofNat 157414405065116, Int.negSucc 2321223349031236, Int.negSucc 761422752119379,
    Int.ofNat 1371643501455679, Int.ofNat 498116332502246, Int.negSucc 801445070556916, Int.negSucc 172706159259740, Int.ofNat 427896513404676, Int.ofNat 35034524368395, Int.negSucc 198308598034965, Int.negSucc 15187894547260,
    Int.ofNat 75310564957429, Int.ofNat 20405003353794, Int.negSucc 21696573650507, Int.negSucc 19753813193673, Int.ofNat 4879305088197, Int.ofNat 13909782506741, Int.negSucc 2327649995531, Int.negSucc 7401507769105,
    Int.ofNat 2425605851182, Int.ofNat 2650638656645, Int.negSucc 1769373941501, Int.negSucc 342825012395, Int.ofNat 742418258448, Int.negSucc 218672652415, Int.negSucc 115417292401, Int.ofNat 121869607026,
    Int.negSucc 37249719272, Int.negSucc 8540332153, Int.ofNat 13908766311, Int.negSucc 6155797016, Int.ofNat 1600202461, Int.ofNat 183387834, Int.negSucc 262838118, Int.ofNat 146020032,
    Int.negSucc 48960844, Int.ofNat 13534736, Int.negSucc 2992988, Int.ofNat 561693, Int.negSucc 89566, Int.ofNat 12220, Int.negSucc 1434, Int.ofNat 143,
    Int.negSucc 15, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 3, Int.negSucc 0
]
]

private def st_LHB_cc0_p3 : List (List Int) := [
  [
    Int.ofNat 23454366913039742033, Int.negSucc 45093839533461999996, Int.ofNat 39841769800844653348, Int.negSucc 31844733834090028571, Int.ofNat 22440260331609570629, Int.negSucc 13428030703685777488, Int.ofNat 6451120593355140502, Int.negSucc 2271546416459987406,
    Int.ofNat 503490477439191870, Int.negSucc 77646116213322536, Int.ofNat 41230802802451211, Int.ofNat 10489116502539923, Int.negSucc 77907536284563092, Int.ofNat 78092920228093899, Int.ofNat 3587230219768379, Int.negSucc 97634215791568004,
    Int.ofNat 101764046134125742, Int.negSucc 1106765717289057, Int.negSucc 83757747230639965, Int.ofNat 50683423281168492, Int.ofNat 35596080574922942, Int.negSucc 49643298953431960, Int.negSucc 5817378428139277, Int.ofNat 32653749774873944,
    Int.negSucc 4704678663701070, Int.negSucc 17570949161344797, Int.ofNat 5410886660793798, Int.ofNat 8445752663341646, Int.negSucc 3264611220419495, Int.negSucc 3943503144086989, Int.ofNat 1344467424527584, Int.ofNat 2079669346110214,
    Int.negSucc 343399871616107, Int.negSucc 1348830937591685, Int.negSucc 18552939575634, Int.ofNat 912593423140968, Int.ofNat 108920642081302, Int.negSucc 540409507159147, Int.negSucc 107789108019434, Int.ofNat 265059697052992,
    Int.ofNat 78267919891855, Int.negSucc 110135882351979, Int.negSucc 46489885653077, Int.ofNat 42682125866355, Int.ofNat 22878645607988, Int.negSucc 18086138776815, Int.negSucc 8520570558453, Int.ofNat 8540471550272,
    Int.ofNat 1489217299553, Int.negSucc 3591475259510, Int.ofNat 687866715894, Int.ofNat 961455835629, Int.negSucc 637401433087, Int.negSucc 1644123063, Int.ofNat 190983737279, Int.negSucc 100196695570,
    Int.ofNat 5121601905, Int.ofNat 20982338315, Int.negSucc 12827998785, Int.ofNat 4069964920, Int.ofNat 60429140, Int.negSucc 536185186, Int.ofNat 346677686, Int.negSucc 126404694,
    Int.ofNat 37122897, Int.negSucc 8626902, Int.ofNat 1691162, Int.negSucc 280710, Int.ofNat 39843, Int.negSucc 4870, Int.ofNat 514, Int.negSucc 49,
    Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.negSucc 4574935643373136973, Int.ofNat 8468101554832627296, Int.negSucc 6574120141969148941, Int.ofNat 3997689498946489016, Int.negSucc 1619902523801359452, Int.ofNat 244720501229536992, Int.negSucc 49367973131149811, Int.ofNat 506131569672373122,
    Int.negSucc 893134324709250174, Int.ofNat 863889026848717538, Int.negSucc 549735213160366344, Int.ofNat 241322462846998417, Int.negSucc 86275449996331409, Int.ofNat 55012950881080061, Int.negSucc 58669045721130479, Int.ofNat 36433902415092400,
    Int.ofNat 13516076989052441, Int.negSucc 42182892688159632, Int.ofNat 15290901035193328, Int.ofNat 28101795283841830, Int.negSucc 24785282633640057, Int.negSucc 15414584518019037, Int.ofNat 27599976161802352, Int.ofNat 1970946144163336,
    Int.negSucc 21903656256397287, Int.ofNat 5841258235848325, Int.ofNat 12701388481909367, Int.negSucc 6787642790438710, Int.negSucc 5760242776499957, Int.ofNat 4733495913061759, Int.ofNat 2325348084970360, Int.negSucc 2479582829527756,
    Int.negSucc 1156593256480394, Int.ofNat 950958123941328, Int.ofNat 807283745119596, Int.negSucc 192203568688130, Int.negSucc 566225963517975, Int.negSucc 57897869227382, Int.ofNat 331693573851173, Int.ofNat 80522074536879,
    Int.negSucc 163582147522209, Int.negSucc 45892688941371, Int.ofNat 73480569020173, Int.ofNat 16387083475171, Int.negSucc 32345200402397, Int.negSucc 1457196400079, Int.ofNat 13398530459658, Int.negSucc 3209639297509,
    Int.negSucc 4252165024807, Int.ofNat 2802581347742, Int.ofNat 493612092044, Int.negSucc 1203109294257, Int.ofNat 364193096980, Int.ofNat 210304032385, Int.negSucc 208228661668, Int.ofNat 50093115143,
    Int.ofNat 23893085551, Int.negSucc 24310231547, Int.ofNat 9792313247, Int.negSucc 881292250, Int.negSucc 888379458, Int.ofNat 738663882, Int.negSucc 299079513, Int.ofNat 94356426,
    Int.negSucc 23218301, Int.ofNat 4792405, Int.negSucc 836904, Int.ofNat 125605, Int.negSucc 16441, Int.ofNat 1905, Int.negSucc 201, Int.ofNat 17,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 738247643789564611, Int.negSucc 1390332021860014501, Int.ofNat 1176501982085989375, Int.negSucc 948834234498108359, Int.ofNat 821112762875281945, Int.negSucc 816777880017605530, Int.ofNat 843170484205687034, Int.negSucc 778558741193415148,
    Int.ofNat 589297590224171341, Int.negSucc 351965330633982544, Int.ofNat 167710955024232566, Int.negSucc 74433448380013726, Int.ofNat 43362502773572213, Int.negSucc 29688530222226360, Int.ofNat 10898568917552047, Int.ofNat 10762492553611065,
    Int.negSucc 18984777371524817, Int.ofNat 6388718014677791, Int.ofNat 9087572427002507, Int.negSucc 3591873097141939, Int.negSucc 14510549028012406, Int.ofNat 12836144246447639, Int.ofNat 10443970180536345, Int.negSucc 20542133980883812,
    Int.ofNat 1936432773621991, Int.ofNat 16065953154141080, Int.negSucc 8358197187845049, Int.negSucc 7751371460126216, Int.ofNat 7891954065158340, Int.ofNat 2411695396760399, Int.negSucc 5109708878120319, Int.negSucc 388761630322433,
    Int.ofNat 2574470789293536, Int.negSucc 13864335903270, Int.negSucc 993835970246229, Int.negSucc 15400712559007, Int.ofNat 277239445990890, Int.ofNat 55286058973074, Int.negSucc 55770778945246, Int.negSucc 54309091067228,
    Int.ofNat 18325495370566, Int.ofNat 37919636758740, Int.negSucc 18589402939269, Int.negSucc 20976022628999, Int.ofNat 17264531956373, Int.ofNat 8002844919969, Int.negSucc 11660476347916, Int.negSucc 733326622323,
    Int.ofNat 5526180102853, Int.negSucc 1474723486861, Int.negSucc 1569968461752, Int.ofNat 1107235613274, Int.ofNat 46805530538, Int.negSucc 345603518518, Int.ofNat 152697874778, Int.ofNat 8247453521,
    Int.negSucc 39993850487, Int.ofNat 21324488796, Int.negSucc 4018328413, Int.negSucc 1059499563, Int.ofNat 1408266195, Int.negSucc 647125553, Int.ofNat 220521446, Int.negSucc 57355055,
    Int.ofNat 12388670, Int.negSucc 2249802, Int.ofNat 349991, Int.negSucc 47443, Int.ofNat 5705, Int.negSucc 623, Int.ofNat 60, Int.negSucc 6,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.negSucc 550585107890767060, Int.ofNat 1143816747676657104, Int.negSucc 1265352267681457269, Int.ofNat 1405268810540703325, Int.negSucc 1415713940001709067, Int.ofNat 1162572801821066949, Int.negSucc 676027681385031463, Int.ofNat 161655200244646157,
    Int.ofNat 166701370498474437, Int.negSucc 247946879172057997, Int.ofNat 176497820832718520, Int.negSucc 80706911981190624, Int.ofNat 26819114939257821, Int.negSucc 13470769607359481, Int.ofNat 15830815858841777, Int.negSucc 15988538061622926,
    Int.ofNat 9057353732366531, Int.negSucc 1340450516977740, Int.ofNat 122501588917057, Int.negSucc 2358914181888289, Int.negSucc 2981990483031957, Int.ofNat 13505027095733855, Int.negSucc 11934907653563145, Int.negSucc 5433813907137581,
    Int.ofNat 17023653521398780, Int.negSucc 6555646813314534, Int.negSucc 9985848971687216, Int.ofNat 9749991963888797, Int.ofNat 2697683271660600, Int.negSucc 7274393874689643, Int.ofNat 539266888397376, Int.ofNat 4090246280258317,
    Int.negSucc 1205440282808506, Int.negSucc 1919115695048450, Int.ofNat 977130906493212, Int.ofNat 792014282956262, Int.negSucc 589088338821237, Int.negSucc 320486535300233, Int.ofNat 286023944072422, Int.ofNat 148321485988526,
    Int.negSucc 115055169440081, Int.negSucc 79922983225980, Int.ofNat 42036364433450, Int.ofNat 43558802110821, Int.negSucc 17977669762370, Int.negSucc 20554565425628, Int.ofNat 10128459541075, Int.ofNat 7013606828490,
    Int.negSucc 5542488036168, Int.negSucc 989483131572, Int.ofNat 2186938989213, Int.negSucc 502231678111, Int.negSucc 432020263980, Int.ofNat 335623361543, Int.negSucc 53766215103, Int.negSucc 53468059054,
    Int.ofNat 41537375394, Int.negSucc 11914843063, Int.negSucc 322560558, Int.ofNat 2401332041, Int.negSucc 1293779271, Int.ofNat 479039112, Int.negSucc 131316119, Int.ofNat 29419371,
    Int.negSucc 5456565, Int.ofNat 850080, Int.negSucc 111701, Int.ofNat 12231, Int.negSucc 1060, Int.ofNat 55, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 247552124777323701, Int.negSucc 499518919281841324, Int.ofNat 505874758652909342, Int.negSucc 481883274034819791, Int.ofNat 373751237229697628, Int.negSucc 161227883332718982, Int.negSucc 92077763956594092, Int.ofNat 273135862121041346,
    Int.negSucc 314398440714441853, Int.ofNat 243391101905367792, Int.negSucc 140700553875402153, Int.ofNat 66246503994736372, Int.negSucc 31030741556785556, Int.ofNat 17860105471083347, Int.negSucc 10376031087322689, Int.ofNat 2492294310854324,
    Int.ofNat 4518101134902573, Int.negSucc 7990994765052151, Int.ofNat 8244261583573524, Int.negSucc 7954349303792412, Int.ofNat 6422553536123381, Int.ofNat 770401031579039, Int.negSucc 11440504502589796, Int.ofNat 13351616076618937,
    Int.negSucc 897719661529948, Int.negSucc 12136002261056114, Int.ofNat 9498963840696645, Int.ofNat 3790530492840845, Int.negSucc 8782343039489688, Int.ofNat 1246289893655538, Int.ofNat 5068897710124120, Int.negSucc 2407511822780710,
    Int.negSucc 2394322177717117, Int.ofNat 2035785378150159, Int.ofNat 1091984965229168, Int.negSucc 1355171151689221, Int.negSucc 527482444983315, Int.ofNat 757302906658925, Int.ofNat 268519597908959, Int.negSucc 362217937250025,
    Int.negSucc 134727398690385, Int.ofNat 155985172348895, Int.ofNat 61242594174366, Int.negSucc 65845920467131, Int.negSucc 22024658519311, Int.ofNat 28254407313414, Int.ofNat 3978499590686, Int.negSucc 11082794684588,
    Int.ofNat 1585042669072, Int.ofNat 3139916067886, Int.negSucc 1635008157257, Int.negSucc 276600720493, Int.ofNat 589707436987, Int.negSucc 205337483558, Int.negSucc 46320226980, Int.ofNat 71901707199,
    Int.negSucc 28751681177, Int.ofNat 2958986896, Int.ofNat 3593014735, Int.negSucc 2407603635, Int.ofNat 980068507, Int.negSucc 284347301, Int.ofNat 66257822, Int.negSucc 12583818,
    Int.ofNat 1966613, Int.negSucc 249063, Int.ofNat 23599, Int.negSucc 1036, Int.negSucc 193, Int.ofNat 64, Int.negSucc 14, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 89913666362121883, Int.negSucc 202316427952264688, Int.ofNat 266978883653900068, Int.negSucc 353164719216223196, Int.ofNat 412153048422892148, Int.negSucc 392658660757611895, Int.ofNat 287043972769364616, Int.negSucc 143802222517017246,
    Int.ofNat 28992545561497092, Int.ofNat 24484602269295084, Int.negSucc 28829048145765651, Int.ofNat 15833205014885775, Int.negSucc 6833670081459395, Int.ofNat 6075597950689392, Int.negSucc 8886131045433728, Int.ofNat 10737729122292610,
    Int.negSucc 9587045381439173, Int.ofNat 5461624290345290, Int.negSucc 281472858276816, Int.negSucc 4822952808880869, Int.ofNat 8859176186154481, Int.negSucc 9977249006937963, Int.ofNat 4568484651960947, Int.ofNat 6216266854115097,
    Int.negSucc 12255333323259735, Int.ofNat 6062302796275267, Int.ofNat 6111288821212877, Int.negSucc 9475544681695395, Int.ofNat 1084885669029697, Int.ofNat 5921653667837934, Int.negSucc 3434724714009236, Int.negSucc 2379421398298966,
    Int.ofNat 2969680910796365, Int.ofNat 832618405586913, Int.negSucc 1956986444695284, Int.negSucc 383102448133766, Int.ofNat 1126004923871026, Int.ofNat 222030479096638, Int.negSucc 576325387075574, Int.negSucc 114330171673224,
    Int.ofNat 266779436538177, Int.ofNat 42091691304166, Int.negSucc 114981159267511, Int.negSucc 5005508011690, Int.ofNat 45663171710626, Int.negSucc 7314651776813, Int.negSucc 14900738355515, Int.ofNat 7016138864418,
    Int.ofNat 2789334109164, Int.negSucc 3366414953894, Int.ofNat 454310800497, Int.ofNat 825650761630, Int.negSucc 498756106433, Int.ofNat 19446596099, Int.ofNat 108824330730, Int.negSucc 60250989954,
    Int.ofNat 11873471570, Int.ofNat 4439613585, Int.negSucc 4162821677, Int.ofNat 1892179781, Int.negSucc 584910215, Int.ofNat 143035306, Int.negSucc 28342808, Int.ofNat 4641550,
    Int.negSucc 631524, Int.ofNat 70510, Int.negSucc 6161, Int.ofNat 358, Int.negSucc 6, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 109812579181007512, Int.ofNat 231578185693345077, Int.negSucc 262766474219110419, Int.ofNat 291025287718107584, Int.negSucc 273426148435530210, Int.ofNat 181544930589238374, Int.negSucc 39462525129950514, Int.negSucc 85760647970766534,
    Int.ofNat 140888842334750957, Int.negSucc 125827517928280490, Int.ofNat 79782015445530687, Int.negSucc 39924488579534734, Int.ofNat 18303817499767898, Int.negSucc 9476747174673999, Int.ofNat 4616236233307637, Int.negSucc 244561076067958,
    Int.negSucc 4350868859612757, Int.ofNat 7505561712904695, Int.negSucc 8279948622590156, Int.ofNat 6193114024470147, Int.negSucc 1409291575901594, Int.negSucc 4563788187425287, Int.ofNat 9360365750363991, Int.negSucc 8010399748520750,
    Int.negSucc 162645963898796, Int.ofNat 8456042732774444, Int.negSucc 8223886666805536, Int.negSucc 701593483408597, Int.ofNat 6980921227928019, Int.negSucc 3861539281101770, Int.negSucc 2574885686660527, Int.ofNat 3843479624893040,
    Int.ofNat 192808419048410, Int.negSucc 2386997433972547, Int.ofNat 261735273500693, Int.ofNat 1235003656928614, Int.negSucc 153455511732128, Int.negSucc 594663492030146, Int.ofNat 68558043204707, Int.ofNat 274271827172560,
    Int.negSucc 48280245481054, Int.negSucc 118310938252369, Int.ofNat 41273740293926, Int.ofNat 43472390183443, Int.negSucc 29154546340604, Int.negSucc 10260130812548, Int.ofNat 15183917261169, Int.negSucc 922167689297,
    Int.negSucc 5272742259564, Int.ofNat 2225140755004, Int.ofNat 817158221007, Int.negSucc 977740209212, Int.ofNat 207398460174, Int.ofNat 138544166589, Int.negSucc 112872593186, Int.ofNat 31436668391,
    Int.ofNat 3676889403, Int.negSucc 6676457017, Int.ofNat 3448631341, Int.negSucc 1138982831, Int.ofNat 292711062, Int.negSucc 60768071, Int.ofNat 10577187, Int.negSucc 1609683,
    Int.ofNat 230327, Int.negSucc 34844, Int.ofNat 6108, Int.negSucc 1194, Int.ofNat 231, Int.negSucc 44, Int.ofNat 4, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 8345316974012139, Int.ofNat 20908196012301304, Int.negSucc 34347456645244955, Int.ofNat 56517358472803030, Int.negSucc 83287914999324837, Int.ofNat 103981969275464283, Int.negSucc 107675075660336228, Int.ofNat 90482864005931221,
    Int.negSucc 60960827786393651, Int.ofNat 31941915305205111, Int.negSucc 12529098294548492, Int.ofNat 2487168394928145, Int.ofNat 1943681447936766, Int.negSucc 4546948334119291, Int.ofNat 6106818754925724, Int.negSucc 6381133241188961,
    Int.ofNat 5028550550632157, Int.negSucc 1839101042508041, Int.negSucc 2008824819954789, Int.ofNat 5633227805407604, Int.negSucc 7077363449383602, Int.ofNat 5500035885005025, Int.negSucc 617940678181269, Int.negSucc 5563492901424798,
    Int.ofNat 8112525986205116, Int.negSucc 4142820036230471, Int.negSucc 3715660539789628, Int.ofNat 7363551637300051, Int.negSucc 2904767545695020, Int.negSucc 3569997657739098, Int.ofNat 4514448350612544, Int.negSucc 91889469385310,
    Int.negSucc 2894702885143980, Int.ofNat 1156366888509856, Int.ofNat 1201032803487207, Int.negSucc 884277495185900, Int.negSucc 366001600456360, Int.ofNat 475869640989497, Int.ofNat 91081605053330, Int.negSucc 239805753042814,
    Int.negSucc 17571369941211, Int.ofNat 123866982809784, Int.negSucc 5459181542778, Int.negSucc 60751804185452, Int.ofNat 12741467748233, Int.ofNat 24281658827311, Int.negSucc 10801951538113, Int.negSucc 6270726775840,
    Int.ofNat 5558135370301, Int.ofNat 158188191691, Int.negSucc 1650091666228, Int.ofNat 608277943388, Int.ofNat 131343582337, Int.negSucc 192190284619, Int.ofNat 68981628358, Int.negSucc 1073183526,
    Int.negSucc 9912659935, Int.ofNat 5959416741, Int.negSucc 2106957264, Int.ofNat 567311601, Int.negSucc 122167004, Int.ofNat 21988527, Int.negSucc 3474047, Int.ofNat 522730,
    Int.negSucc 84304, Int.ofNat 15635, Int.negSucc 3147, Int.ofNat 616, Int.negSucc 112, Int.ofNat 15, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LHB_cc0_p4 : List (List Int) := [
  [
    Int.ofNat 45213927059692373, Int.negSucc 97485710784764671, Int.ofNat 116703017885268331, Int.negSucc 138164317594577060, Int.ofNat 140621021260279799, Int.negSucc 107438049399469418, Int.ofNat 45504184915072608, Int.ofNat 15762660559500701,
    Int.negSucc 49332845162893355, Int.ofNat 50633528938249195, Int.negSucc 34567319415637972, Int.ofNat 18022593708527634, Int.negSucc 7901043537563731, Int.ofNat 3137799834295625, Int.negSucc 271146350346913, Int.negSucc 2046020584682092,
    Int.ofNat 4105208555599048, Int.negSucc 5122505610311912, Int.ofNat 4584286346773511, Int.negSucc 2301373838233888, Int.negSucc 1248863482332075, Int.ofNat 4594389507303731, Int.negSucc 6035644713857844, Int.ofNat 3962604931598021,
    Int.ofNat 1140660868399260, Int.negSucc 5789896394273786, Int.ofNat 5644431841177833, Int.negSucc 343668529875103, Int.negSucc 4823669007477867, Int.ofNat 4347030189015637, Int.ofNat 615195885709166, Int.negSucc 3555401666251989,
    Int.ofNat 1687616282759143, Int.ofNat 1347128118138825, Int.negSucc 1748472350394649, Int.negSucc 52288085459238, Int.ofNat 1085219884837530, Int.negSucc 273606381663977, Int.negSucc 543905865322056, Int.ofNat 220921859264808,
    Int.ofNat 244928302645757, Int.negSucc 125905453117467, Int.negSucc 98445949298146, Int.ofNat 64666783446031, Int.ofNat 30852050285993, Int.negSucc 29857565601163, Int.negSucc 4612084227020, Int.ofNat 10903781710784,
    Int.negSucc 1729987251363, Int.negSucc 2458306306122, Int.ofNat 1332594783477, Int.ofNat 37313354751, Int.negSucc 300185500943, Int.ofNat 134004548173, Int.negSucc 13693162039, Int.negSucc 13497883222,
    Int.ofNat 9783456799, Int.negSucc 3716445463, Int.ofNat 1048881064, Int.negSucc 233591310, Int.ofNat 42789931, Int.negSucc 6597946, Int.ofNat 853619, Int.negSucc 82629,
    Int.ofNat 545, Int.ofNat 2902, Int.negSucc 1138, Int.ofNat 313, Int.negSucc 73, Int.ofNat 13, Int.negSucc 5, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 9432580417834288, Int.ofNat 20017942886680791, Int.negSucc 22488159351121604, Int.ofNat 22399524976797202, Int.negSucc 13183092845328998, Int.negSucc 7344185527016862, Int.ofNat 31611988236982851, Int.negSucc 46558521230755057,
    Int.ofNat 45217375303572318, Int.negSucc 31792204175125767, Int.ofNat 16090173043657273, Int.negSucc 4965728262957932, Int.negSucc 681862080246708, Int.ofNat 2761017689825468, Int.negSucc 3207486822625301, Int.ofNat 2604644440301749,
    Int.negSucc 1237862765263637, Int.negSucc 692717581354866, Int.ofNat 2738375625990925, Int.negSucc 3983803955277815, Int.ofNat 3921818246806919, Int.negSucc 1961367885671483, Int.negSucc 1207506920998663, Int.ofNat 4097062168071487,
    Int.negSucc 4833148810299517, Int.ofNat 1926241327791890, Int.ofNat 2552404720386861, Int.negSucc 4922694278295602, Int.ofNat 2784254830521295, Int.ofNat 2074280086215512, Int.negSucc 3939662691546760, Int.ofNat 1309872970773678,
    Int.ofNat 1859292563105366, Int.negSucc 2319060581242261, Int.ofNat 45018230504471, Int.ofNat 1749987211759597, Int.negSucc 672344981776773, Int.negSucc 937436352242999, Int.ofNat 567633442279904, Int.ofNat 402282898636162,
    Int.negSucc 324092144310574, Int.negSucc 138368264317000, Int.ofNat 152214341867399, Int.ofNat 31063137217798, Int.negSucc 60370433897490, Int.ofNat 1730246649504, Int.ofNat 18500376778683, Int.negSucc 5507593099324,
    Int.negSucc 3267076166003, Int.ofNat 2492571498855, Int.negSucc 212158248777, Int.negSucc 432689176606, Int.ofNat 237209875181, Int.negSucc 39606568171, Int.negSucc 16581929098, Int.ofNat 15268621901,
    Int.negSucc 6248014304, Int.ofNat 1848787718, Int.negSucc 426734194, Int.ofNat 80267251, Int.negSucc 12387659, Int.ofNat 1428632, Int.negSucc 33642, Int.negSucc 52733,
    Int.ofNat 24117, Int.negSucc 7573, Int.ofNat 1955, Int.negSucc 437, Int.ofNat 83, Int.negSucc 17, Int.ofNat 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 15595333274230709, Int.ofNat 33932851551484083, Int.negSucc 42079032184614560, Int.ofNat 52020263413428565, Int.negSucc 56707537542973479, Int.ofNat 48797382879876724, Int.negSucc 29273932614391374, Int.ofNat 6785846016710953,
    Int.ofNat 8283652262252254, Int.negSucc 12738349535688291, Int.ofNat 9878332718956237, Int.negSucc 5294299956876169, Int.ofNat 1924822098150127, Int.ofNat 87257294046488, Int.negSucc 1222985641821550, Int.ofNat 2238195743122877,
    Int.negSucc 2575871998433246, Int.ofNat 2555971484136077, Int.negSucc 1520328811415808, Int.negSucc 74686041468745, Int.ofNat 1862318554719387, Int.negSucc 3296966418717103, Int.ofNat 3022042188709127, Int.negSucc 1410515194314228,
    Int.negSucc 1546332502163959, Int.ofNat 3757268578612737, Int.negSucc 3122917858434441, Int.ofNat 262285740484319, Int.ofNat 3179529058216535, Int.negSucc 3410478742858814, Int.ofNat 61573020310687, Int.ofNat 2496976397962129,
    Int.negSucc 2202672443675677, Int.negSucc 278257162710512, Int.ofNat 2223052184031269, Int.negSucc 876725509245436, Int.negSucc 1350266954198424, Int.ofNat 917789534474662, Int.ofNat 588339406861218, Int.negSucc 573916303778975,
    Int.negSucc 179997197760088, Int.ofNat 273060226842558, Int.ofNat 23008739055930, Int.negSucc 102811965704297, Int.ofNat 14262172937174, Int.ofNat 28281349394856, Int.negSucc 11734096566793, Int.negSucc 3884354731441,
    Int.ofNat 4176157755865, Int.negSucc 695004874068, Int.negSucc 578162028575, Int.ofNat 389015508177, Int.negSucc 85478951538, Int.negSucc 17790879332, Int.ofNat 22720742620, Int.negSucc 10031218372,
    Int.ofNat 3105111531, Int.negSucc 740335177, Int.ofNat 142915311, Int.negSucc 22666056, Int.ofNat 2813968, Int.negSucc 185846, Int.negSucc 35497, Int.ofNat 19119,
    Int.negSucc 5160, Int.ofNat 976, Int.negSucc 119, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 9306163336106094, Int.negSucc 20436654908469835, Int.ofNat 25327336195471524, Int.negSucc 29946349845521982, Int.ofNat 28079876342966984, Int.negSucc 15517796652172584, Int.negSucc 3616713791122342, Int.ofNat 19586143165224289,
    Int.negSucc 24518699729920785, Int.ofNat 19604064039056981, Int.negSucc 10587017716450156, Int.ofNat 3706690852945339, Int.ofNat 83228108104057, Int.negSucc 1022620547366288, Int.ofNat 1075366061587240, Int.negSucc 389772434803543,
    Int.negSucc 468261573216275, Int.ofNat 1280418569433046, Int.negSucc 2119650849695852, Int.ofNat 2010854343235623, Int.negSucc 1595652343059000, Int.ofNat 56537744691400, Int.ofNat 1532593841706741, Int.negSucc 2515850345938954,
    Int.ofNat 2505435917772538, Int.negSucc 401132333121571, Int.negSucc 1794327961315199, Int.ofNat 2929216580073158, Int.negSucc 1847411706168249, Int.negSucc 1338953211305144, Int.ofNat 2712533385846219, Int.negSucc 1337590517610903,
    Int.negSucc 918241246290834, Int.ofNat 2263608495554064, Int.negSucc 719270824476008, Int.negSucc 1669404529183532, Int.ofNat 1126575118461276, Int.ofNat 785008102730826, Int.negSucc 815719144042862, Int.negSucc 227435106723687,
    Int.ofNat 412475319005555, Int.ofNat 8920225125776, Int.negSucc 154940044950945, Int.ofNat 32968637116690, Int.ofNat 39868149284558, Int.negSucc 20621787720467, Int.negSucc 4123945800174, Int.ofNat 6417089531513,
    Int.negSucc 1479292105109, Int.negSucc 718780213019, Int.ofNat 597175198220, Int.negSucc 158315729382, Int.negSucc 15226713963, Int.ofNat 32304709690, Int.negSucc 15420044209, Int.ofNat 4989348170,
    Int.negSucc 1226262152, Int.ofNat 241347055, Int.negSucc 38617346, Int.ofNat 4989618, Int.negSucc 580676, Int.ofNat 135375, Int.negSucc 69643, Int.ofNat 33077,
    Int.negSucc 12540, Int.ofNat 3910, Int.negSucc 1037, Int.ofNat 234, Int.negSucc 48, Int.ofNat 7, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 3976985902927412, Int.negSucc 8379861512385524, Int.ofNat 10498953605297365, Int.negSucc 13231021265347046, Int.ofNat 16287480892961406, Int.negSucc 17131444822657217, Int.ofNat 15397744575624906, Int.negSucc 10800500100048244,
    Int.ofNat 5965251575026441, Int.negSucc 2129338935089949, Int.ofNat 480865763969726, Int.negSucc 143509220693067, Int.ofNat 442604515363952, Int.negSucc 941926873646775, Int.ofNat 1094235755678260, Int.negSucc 1434243149033267,
    Int.ofNat 1067635728608477, Int.negSucc 868604207189692, Int.negSucc 20812514382403, Int.ofNat 793475678900639, Int.negSucc 1450324615086596, Int.ofNat 1869744999093316, Int.negSucc 1101694986558265, Int.ofNat 182198380394409,
    Int.ofNat 1381726388480838, Int.negSucc 2188031496846325, Int.ofNat 1414052456701626, Int.ofNat 22925826445685, Int.negSucc 2005089292604839, Int.ofNat 2135986289856909, Int.negSucc 106358552399040, Int.negSucc 1488639445982291,
    Int.ofNat 1783671752040428, Int.negSucc 224270525308602, Int.negSucc 1772276424221630, Int.ofNat 1081997040375531, Int.ofNat 957908228632685, Int.negSucc 973378715752281, Int.negSucc 285986875283009, Int.ofNat 544176005939911,
    Int.negSucc 4322402682396, Int.negSucc 211436927605936, Int.ofNat 55572043635536, Int.ofNat 52637457254546, Int.negSucc 31802286973923, Int.negSucc 3897146799205, Int.ofNat 9170692845623, Int.negSucc 2596765310839,
    Int.negSucc 835447019247, Int.ofNat 864340781486, Int.negSucc 263741240631, Int.negSucc 6836413426, Int.ofNat 43970242907, Int.negSucc 22704922646, Int.ofNat 7672152128, Int.negSucc 1946148017,
    Int.ofNat 392748364, Int.negSucc 64008481, Int.ofNat 8368814, Int.negSucc 1017758, Int.ofNat 274501, Int.negSucc 147678, Int.ofNat 69794, Int.negSucc 26209,
    Int.ofNat 8089, Int.negSucc 2116, Int.ofNat 474, Int.negSucc 95, Int.ofNat 14, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 5894959915163079, Int.ofNat 13043937675064464, Int.negSucc 16420768437472062, Int.ofNat 20168371260618981, Int.negSucc 20537094845045323, Int.ofNat 14644547988601530, Int.negSucc 4168567341037335, Int.negSucc 5752552877190785,
    Int.ofNat 10146771695360882, Int.negSucc 9162366930644116, Int.ofNat 5208441772243292, Int.negSucc 2111754886594412, Int.ofNat 191822216929094, Int.ofNat 30335334093120, Int.negSucc 55866182076809, Int.negSucc 419398453777511,
    Int.ofNat 753198077591241, Int.negSucc 965077977390442, Int.ofNat 1178832132882153, Int.negSucc 704873074355396, Int.ofNat 390063496604909, Int.ofNat 564531130893453, Int.negSucc 1154083300774902, Int.ofNat 1324764510742379,
    Int.negSucc 1088087815924108, Int.negSucc 246490952874870, Int.ofNat 1164659958228701, Int.negSucc 1590123960029416, Int.ofNat 962025368257401, Int.ofNat 877276454746955, Int.negSucc 1597759928080770, Int.ofNat 935602324570638,
    Int.ofNat 380856578114806, Int.negSucc 1585085062902324, Int.ofNat 774060024022497, Int.ofNat 1058498704016535, Int.negSucc 985314068899417, Int.negSucc 355154355725918, Int.ofNat 636489644826833, Int.negSucc 7414724952337,
    Int.negSucc 264344338996641, Int.ofNat 77548445160132, Int.ofNat 65792927311819, Int.negSucc 44202411543390, Int.negSucc 3293798737720, Int.ofNat 12300687555221, Int.negSucc 4016911582861, Int.negSucc 914877714129,
    Int.ofNat 1186166961970, Int.negSucc 404145420409, Int.ofNat 9054108542, Int.ofNat 57496297390, Int.negSucc 32081853641, Int.ofNat 11291496499, Int.negSucc 2949428385, Int.ofNat 610923002,
    Int.negSucc 103397569, Int.ofNat 14926214, Int.negSucc 2217603, Int.ofNat 479134, Int.negSucc 120153, Int.ofNat 11507, Int.ofNat 11468, Int.negSucc 9011,
    Int.ofNat 4075, Int.negSucc 1403, Int.ofNat 394, Int.negSucc 97, Int.ofNat 18, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.negSucc 149031419213025, Int.negSucc 99897267923584, Int.ofNat 407478213869408, Int.negSucc 748115107130118, Int.negSucc 641224828011019, Int.ofNat 3328188198792798, Int.negSucc 6861335843495550, Int.ofNat 8510557222641691,
    Int.negSucc 8035378259724699, Int.ofNat 5554149201922751, Int.negSucc 3214537938478025, Int.ofNat 1557939993789597, Int.negSucc 904494933353691, Int.ofNat 763026036484592, Int.negSucc 596133148744754, Int.ofNat 638681833004061,
    Int.negSucc 217402023787710, Int.ofNat 89577322063719, Int.ofNat 460170113237574, Int.negSucc 700761801074496, Int.ofNat 859385240067285, Int.negSucc 854031295486925, Int.ofNat 216374805681259, Int.ofNat 225280855631115,
    Int.negSucc 967203508083822, Int.ofNat 1129719936431920, Int.negSucc 538699009613772, Int.negSucc 167833305136853, Int.ofNat 1176293450732394, Int.negSucc 1152539335977932, Int.ofNat 56629882334620, Int.ofNat 799045590330860,
    Int.negSucc 1135879183785797, Int.ofNat 312424928724683, Int.ofNat 1040381681786889, Int.negSucc 834853826241135, Int.negSucc 422951373605061, Int.ofNat 662526139251926, Int.ofNat 6918949303865, Int.negSucc 304404739240835,
    Int.ofNat 93167264373326, Int.ofNat 78383121522644, Int.negSucc 56116144929364, Int.negSucc 2608763925985, Int.ofNat 15581322227441, Int.negSucc 5629602129489, Int.negSucc 956995725856, Int.ofNat 1549891967714,
    Int.negSucc 576590967811, Int.ofNat 33139495590, Int.ofNat 72433659588, Int.negSucc 43571312890, Int.ofNat 15942375921, Int.negSucc 4281257815, Int.ofNat 906242802, Int.negSucc 157102779,
    Int.ofNat 24304505, Int.negSucc 4403028, Int.ofNat 1085024, Int.negSucc 183984, Int.negSucc 69862, Int.ofNat 85026, Int.negSucc 47596, Int.ofNat 19448,
    Int.negSucc 6432, Int.ofNat 1794, Int.negSucc 435, Int.ofNat 90, Int.negSucc 18, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 3036760351882447, Int.negSucc 6691011279354049, Int.ofNat 8248699182993955, Int.negSucc 10213587895388993, Int.ofNat 10858114673954849, Int.negSucc 8907456593909129, Int.ofNat 4666892713787712, Int.negSucc 159082125546115,
    Int.negSucc 2430904578321066, Int.ofNat 2869999678372730, Int.negSucc 1802159330946435, Int.ofNat 910821810780776, Int.negSucc 217357768022940, Int.ofNat 275223996017463, Int.negSucc 235726755309428, Int.ofNat 487835125767070,
    Int.negSucc 532033114786208, Int.ofNat 532866393835801, Int.negSucc 496331632609217, Int.ofNat 115571134658566, Int.ofNat 64337282657058, Int.negSucc 552060925449553, Int.ofNat 685742172029522, Int.negSucc 623646249785597,
    Int.ofNat 377654616943473, Int.ofNat 345468911954549, Int.negSucc 688918858749334, Int.ofNat 811180011806705, Int.negSucc 425176438843653, Int.negSucc 515528817372807, Int.ofNat 850699087390299, Int.negSucc 561273215340445,
    Int.negSucc 125629926032040, Int.ofNat 884994072174368, Int.negSucc 562587084795805, Int.negSucc 467089480676176, Int.ofNat 610586392127692, Int.ofNat 39416365948837, Int.negSucc 323151375935189, Int.ofNat 97350023167395,
    Int.ofNat 89257542094688, Int.negSucc 65506841189965, Int.negSucc 2276532199639, Int.ofNat 18715939907813, Int.negSucc 7247945129577, Int.negSucc 979063999747, Int.ofNat 1934747987374, Int.negSucc 771461528963,
    Int.ofNat 64326640522, Int.ofNat 88235790195, Int.negSucc 56911193089, Int.ofNat 21587886771, Int.negSucc 5959004770, Int.ofNat 1293538563, Int.negSucc 230521798, Int.ofNat 36563625,
    Int.negSucc 6311675, Int.ofNat 1257216, Int.negSucc 100917, Int.negSucc 125991, Int.ofNat 95690, Int.negSucc 40793, Int.ofNat 12085, Int.negSucc 2405,
    Int.ofNat 172, Int.ofNat 93, Int.negSucc 55, Int.ofNat 16, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LHB_cc0_p5 : List (List Int) := [
  [
    Int.negSucc 754637480801172, Int.ofNat 1986990988159946, Int.negSucc 2875123843498722, Int.ofNat 3958120624510482, Int.negSucc 3562701104179475, Int.ofNat 1356832636781590, Int.ofNat 2321750346561607, Int.negSucc 5048303778251015,
    Int.ofNat 5878733484359216, Int.negSucc 4585874408034909, Int.ofNat 2849253636341567, Int.negSucc 1379511241380353, Int.ofNat 696939403859741, Int.negSucc 412827736680494, Int.ofNat 238627140436823, Int.negSucc 180585844154081,
    Int.negSucc 85141244981765, Int.ofNat 149762924246332, Int.negSucc 416397748958767, Int.ofNat 437258746180263, Int.negSucc 434711445582190, Int.ofNat 315260557162010, Int.ofNat 60334363359669, Int.negSucc 264987787019495,
    Int.ofNat 577092667357301, Int.negSucc 537069104341127, Int.ofNat 187464490351090, Int.ofNat 169445977977536, Int.negSucc 634212145789229, Int.ofNat 576156725090849, Int.negSucc 49114240936604, Int.negSucc 387702521257156,
    Int.ofNat 620467978826274, Int.negSucc 251608034737964, Int.negSucc 464524461145287, Int.ofNat 490076339303860, Int.ofNat 82455074107562, Int.negSucc 315299857840996, Int.ofNat 87649857747255, Int.ofNat 97052477743252,
    Int.negSucc 70484326170555, Int.negSucc 2721835114599, Int.ofNat 21368061866033, Int.negSucc 8634496641795, Int.negSucc 1012623027668, Int.ofNat 2313087741452, Int.negSucc 972585817175, Int.ofNat 99558225963,
    Int.ofNat 104371533141, Int.negSucc 71608929023, Int.ofNat 28054872528, Int.negSucc 7937856087, Int.ofNat 1765003297, Int.negSucc 326599213, Int.ofNat 55502779, Int.negSucc 9484048,
    Int.ofNat 893293, Int.ofNat 620048, Int.negSucc 461765, Int.ofNat 135217, Int.ofNat 15155, Int.negSucc 39433, Int.ofNat 25111, Int.negSucc 10985,
    Int.ofNat 3811, Int.negSucc 1109, Int.ofNat 275, Int.negSucc 62, Int.ofNat 10, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 1308733582868311, Int.ofNat 2810059101526377, Int.negSucc 3206697153145659, Int.ofNat 3857260996396917, Int.negSucc 4262271399612005, Int.ofNat 4135175120043748, Int.negSucc 3245461033186147, Int.ofNat 1969794142385981,
    Int.negSucc 827991838665639, Int.ofNat 107180790940536, Int.ofNat 101233583201886, Int.negSucc 197902589510328, Int.ofNat 133397890610934, Int.negSucc 253204272454477, Int.ofNat 231352456684851, Int.negSucc 335584589736683,
    Int.ofNat 290449831632665, Int.negSucc 247141696153284, Int.ofNat 155382374610179, Int.ofNat 58870406463025, Int.negSucc 159642102290876, Int.ofNat 369969632379941, Int.negSucc 364356099151261, Int.ofNat 280056120689974,
    Int.negSucc 98785399588650, Int.negSucc 247422421819328, Int.ofNat 380457303671878, Int.negSucc 404622036948446, Int.ofNat 183117731420323, Int.ofNat 254318301812807, Int.negSucc 421001913127440, Int.ofNat 317366230209869,
    Int.ofNat 8165737159354, Int.negSucc 404559525761967, Int.ofNat 329556526520684, Int.ofNat 122446139523516, Int.negSucc 280685474771907, Int.ofNat 65463649937808, Int.ofNat 100328571929999, Int.negSucc 69830114620757,
    Int.negSucc 4176433010205, Int.ofNat 23206257042629, Int.negSucc 9548991596761, Int.negSucc 1094248462543, Int.ofNat 2652918641647, Int.negSucc 1158536341916, Int.ofNat 133883862715, Int.ofNat 120271174171,
    Int.negSucc 86850474074, Int.ofNat 35029219168, Int.negSucc 10147368303, Int.ofNat 2306182326, Int.negSucc 438134582, Int.ofNat 77512659, Int.negSucc 13652589, Int.ofNat 1035539,
    Int.ofNat 1132673, Int.negSucc 758377, Int.ofNat 196990, Int.ofNat 42226, Int.negSucc 71684, Int.ofNat 42817, Int.negSucc 17984, Int.ofNat 6007,
    Int.negSucc 1678, Int.ofNat 398, Int.negSucc 83, Int.ofNat 13, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 729186455020246, Int.negSucc 1779909585283645, Int.ofNat 2509448720678803, Int.negSucc 3399607677903395, Int.ofNat 3424145958268482, Int.negSucc 2141931135656891, Int.negSucc 245656030201334, Int.ofNat 2288619978210528,
    Int.negSucc 3174187145613768, Int.ofNat 2676091827278105, Int.negSucc 1728828385909943, Int.ofNat 842469655125621, Int.negSucc 399255050097453, Int.ofNat 180163373152906, Int.negSucc 69626369666130, Int.ofNat 2149693952429,
    Int.ofNat 127380082939839, Int.negSucc 164040575389006, Int.ofNat 269197707956876, Int.negSucc 240831249265879, Int.ofNat 205500585862942, Int.negSucc 97815967404918, Int.negSucc 89513875843675, Int.ofNat 192539213865272,
    Int.negSucc 312523265381188, Int.ofNat 254640478740643, Int.negSucc 77174353106659, Int.negSucc 108025822306455, Int.ofNat 313360889537087, Int.negSucc 283979671502597, Int.ofNat 59254158580245, Int.ofNat 157749369318285,
    Int.negSucc 297112479408308, Int.ofNat 167073416190642, Int.ofNat 145589040069776, Int.negSucc 224916552427297, Int.ofNat 35823081280537, Int.ofNat 97919415453974, Int.negSucc 63390111376265, Int.negSucc 6541887501429,
    Int.ofNat 23956272245835, Int.negSucc 9806536029436, Int.negSucc 1250631168408, Int.ofNat 2921498558376, Int.negSucc 1306166281647, Int.ofNat 161224110288, Int.ofNat 135509966548, Int.negSucc 101595442003,
    Int.ofNat 41998288664, Int.negSucc 12439793001, Int.ofNat 2899567519, Int.negSucc 570267628, Int.ofNat 102555170, Int.negSucc 15257151, Int.negSucc 689771, Int.ofNat 1772758,
    Int.negSucc 481598, Int.negSucc 191437, Int.ofNat 228789, Int.negSucc 99325, Int.ofNat 16010, Int.ofNat 8704, Int.negSucc 8658, Int.ofNat 4382,
    Int.negSucc 1650, Int.ofNat 505, Int.negSucc 133, Int.ofNat 28, Int.negSucc 7, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 436773420477187, Int.negSucc 855592063281458, Int.ofNat 728580744621088, Int.negSucc 702666488838542, Int.ofNat 860633992771241, Int.negSucc 1327696328216812, Int.ofNat 1795248881199811, Int.negSucc 1967305496205049,
    Int.ofNat 1662259843320236, Int.negSucc 1073315504532475, Int.ofNat 513295127365324, Int.negSucc 117004767982179, Int.negSucc 49257837002104, Int.ofNat 159264237887656, Int.negSucc 160322808272552, Int.ofNat 192579027616141,
    Int.negSucc 147414732834531, Int.ofNat 108110773625978, Int.negSucc 34116351768943, Int.negSucc 70341730827869, Int.ofNat 129920431303729, Int.negSucc 211533919050911, Int.ofNat 190371222272294, Int.negSucc 133278866597696,
    Int.ofNat 23641328001871, Int.ofNat 132554939780119, Int.negSucc 197288493302204, Int.ofNat 203578406179791, Int.negSucc 94510284845849, Int.negSucc 95521072675300, Int.ofNat 188968235359852, Int.negSucc 170132380347098,
    Int.ofNat 36777153475269, Int.ofNat 144026237392991, Int.negSucc 158220457185265, Int.ofNat 5754608217832, Int.ofNat 89404305621642, Int.negSucc 52187183698476, Int.negSucc 9371647115454, Int.ofNat 23457030504384,
    Int.negSucc 9327683533393, Int.negSucc 1485307704641, Int.ofNat 3089036368694, Int.negSucc 1394623418907, Int.ofNat 175854287301, Int.ofNat 149561893657, Int.negSucc 114715970808, Int.ofNat 48402361355,
    Int.negSucc 14623911115, Int.ofNat 3488576102, Int.negSucc 712099640, Int.ofNat 133893968, Int.negSucc 17963614, Int.negSucc 3642171, Int.ofNat 3456223, Int.negSucc 457294,
    Int.negSucc 729884, Int.ofNat 586348, Int.negSucc 204880, Int.ofNat 2144, Int.ofNat 43752, Int.negSucc 32054, Int.ofNat 15186, Int.negSucc 5623,
    Int.ofNat 1729, Int.negSucc 458, Int.ofNat 103, Int.negSucc 23, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 497681280304861, Int.ofNat 1152962164591243, Int.negSucc 1553141284836755, Int.ofNat 2047115911854928, Int.negSucc 2166247108400108, Int.ofNat 1618924983952879, Int.negSucc 478790249764813, Int.negSucc 615059403198061,
    Int.ofNat 1202429386276173, Int.negSucc 1130913336112790, Int.ofNat 775941500162473, Int.negSucc 395261432681869, Int.ofNat 187990288350685, Int.negSucc 71557016209031, Int.ofNat 13296203090966, Int.ofNat 34519411571834,
    Int.negSucc 92031570856518, Int.ofNat 116321676007088, Int.negSucc 152864441113715, Int.ofNat 131395475012922, Int.negSucc 102006964787625, Int.ofNat 34776537435765, Int.ofNat 53385684673972, Int.negSucc 110913156860141,
    Int.ofNat 159148177650536, Int.negSucc 129030033329231, Int.ofNat 49372159952986, Int.ofNat 44215162718170, Int.negSucc 137285513062280, Int.ofNat 137797771338211, Int.negSucc 57161970563802, Int.negSucc 42156383358559,
    Int.ofNat 119115587239011, Int.negSucc 92658880863691, Int.negSucc 18127360707624, Int.ofNat 75480141407214, Int.negSucc 38186987817131, Int.negSucc 11992414059239, Int.ofNat 21706544025428, Int.negSucc 8165711780025,
    Int.negSucc 1771870201303, Int.ofNat 3133599511392, Int.negSucc 1409758691001, Int.ofNat 173603524946, Int.ofNat 161802616023, Int.negSucc 125002703485, Int.ofNat 53618834211, Int.negSucc 16521020019,
    Int.ofNat 4040197374, Int.negSucc 848923354, Int.ofNat 159048097, Int.negSucc 17564531, Int.negSucc 5742759, Int.ofNat 3357593, Int.ofNat 365935, Int.negSucc 1148728,
    Int.ofNat 582061, Int.negSucc 83066, Int.negSucc 74849, Int.ofNat 64132, Int.negSucc 27574, Int.ofNat 7271, Int.negSucc 688, Int.negSucc 444,
    Int.ofNat 307, Int.negSucc 123, Int.ofNat 35, Int.negSucc 11, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 59471720651174, Int.ofNat 35719290339499, Int.ofNat 225556235505551, Int.negSucc 472814106934975, Int.ofNat 454886226632320, Int.ofNat 43047717307071, Int.negSucc 794123746576175, Int.ofNat 1369346272146445,
    Int.negSucc 1429291168715773, Int.ofNat 1060635782411260, Int.negSucc 564172956476159, Int.ofNat 186566968987127, Int.ofNat 2988886327840, Int.negSucc 86007059140407, Int.ofNat 98156280945874, Int.negSucc 105513674910805,
    Int.ofNat 79735070179708, Int.negSucc 53700863465293, Int.ofNat 9372326365294, Int.ofNat 40561015346495, Int.negSucc 76687152385725, Int.ofNat 110216748684769, Int.negSucc 101665968116452, Int.ofNat 73057799091194,
    Int.negSucc 17053171998925, Int.negSucc 52687385828642, Int.ofNat 91231972490047, Int.negSucc 100517299737766, Int.ofNat 58455606001261, Int.ofNat 17536707199974, Int.negSucc 69518042067281, Int.ofNat 80205278002005,
    Int.negSucc 38668029132331, Int.negSucc 31751213758931, Int.ofNat 57998574621300, Int.negSucc 23782499639235, Int.negSucc 13725701970736, Int.ofNat 18882581887056, Int.negSucc 6498249451791, Int.negSucc 2057788513000,
    Int.ofNat 3044886462311, Int.negSucc 1347490594683, Int.ofNat 153344745706, Int.ofNat 171468666855, Int.negSucc 131505237460, Int.ofNat 57095436286, Int.negSucc 17910742191, Int.ofNat 4499796431,
    Int.negSucc 981617720, Int.ofNat 181799371, Int.negSucc 10393868, Int.negSucc 11602963, Int.ofNat 2772948, Int.ofNat 2951155, Int.negSucc 2518291, Int.ofNat 603094,
    Int.ofNat 327380, Int.negSucc 363025, Int.ofNat 156130, Int.negSucc 20660, Int.negSucc 19996, Int.ofNat 18534, Int.negSucc 9633, Int.ofNat 3786,
    Int.negSucc 1226, Int.ofNat 336, Int.negSucc 83, Int.ofNat 14, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 283301585354137, Int.negSucc 615078389253528, Int.ofNat 749415418981715, Int.negSucc 927555127694878, Int.ofNat 1017710374799946, Int.negSucc 903940681050546, Int.ofNat 571454010138429, Int.negSucc 178687785455170,
    Int.negSucc 115242544117167, Int.ofNat 218228036041459, Int.negSucc 198784084387153, Int.ofNat 125322206044697, Int.negSucc 72896003560232, Int.ofNat 31427035821637, Int.negSucc 4702035050744, Int.negSucc 22758572048618,
    Int.ofNat 49605395151182, Int.negSucc 66407231678358, Int.ofNat 80891234710192, Int.negSucc 73136879940017, Int.ofNat 57376862784990, Int.negSucc 23689645822732, Int.negSucc 17077650610793, Int.ofNat 49943148010467,
    Int.negSucc 74038119620125, Int.ofNat 67104029952177, Int.negSucc 37539634813452, Int.negSucc 4768106901125, Int.ofNat 47720362704280, Int.negSucc 59981180566390, Int.ofNat 39896144630051, Int.negSucc 2278461197966,
    Int.negSucc 34571519884971, Int.ofNat 39568229570773, Int.negSucc 11167982854987, Int.negSucc 14116599410331, Int.ofNat 15324349415949, Int.negSucc 4586367846892, Int.negSucc 2278781545571, Int.ofNat 2827507219492,
    Int.negSucc 1214822082493, Int.ofNat 117287419989, Int.ofNat 177549249337, Int.negSucc 133520604881, Int.ofNat 58489932142, Int.negSucc 18670850796, Int.ofNat 4809104479, Int.negSucc 1076857120,
    Int.ofNat 195390382, Int.negSucc 3978334, Int.negSucc 15254821, Int.ofNat 1695373, Int.ofNat 4901638, Int.negSucc 3327295, Int.ofNat 507547, Int.ofNat 613297,
    Int.negSucc 519361, Int.ofNat 187737, Int.negSucc 6124, Int.negSucc 36405, Int.ofNat 26931, Int.negSucc 12546, Int.ofNat 4487, Int.negSucc 1313,
    Int.ofNat 319, Int.negSucc 68, Int.ofNat 10, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 70766205405040, Int.ofNat 217362123716322, Int.negSucc 437224467053312, Int.ofNat 674735657172285, Int.negSucc 710625503299550, Int.ofNat 369195211224071, Int.ofNat 223348161780727, Int.negSucc 736418944321622,
    Int.ofNat 893719450379770, Int.negSucc 714061526790861, Int.ofNat 401376766488819, Int.negSucc 148134506496752, Int.ofNat 12469408500536, Int.ofNat 42015483119059, Int.negSucc 55074522618461, Int.ofNat 57660186644753,
    Int.negSucc 47158842278781, Int.ofNat 33617966673565, Int.negSucc 11573258120954, Int.negSucc 12431163863289, Int.ofNat 33542429470872, Int.negSucc 50586205200171, Int.ofNat 52108662972473, Int.negSucc 42590551344927,
    Int.ofNat 19354959264546, Int.ofNat 10444880299964, Int.negSucc 32976046872035, Int.ofNat 43816225516279, Int.negSucc 34034059147227, Int.ofNat 8569330760882, Int.ofNat 15906605441839, Int.negSucc 29117457567752,
    Int.ofNat 22847253879991, Int.negSucc 1817974798200, Int.negSucc 13077573257024, Int.ofNat 11472031009625, Int.negSucc 2711717314651, Int.negSucc 2378011689346, Int.ofNat 2501532042714, Int.negSucc 1028876477460,
    Int.ofNat 70693258677, Int.ofNat 179137052788, Int.negSucc 130807972630, Int.ofNat 57622828600, Int.negSucc 18715794527, Int.ofNat 4955676321, Int.negSucc 1132488496, Int.ofNat 187205817,
    Int.ofNat 11639085, Int.negSucc 16173102, Int.negSucc 4919153, Int.ofNat 8902660, Int.negSucc 3076297, Int.negSucc 1078610, Int.ofNat 1494213, Int.negSucc 562549,
    Int.negSucc 56435, Int.ofNat 174839, Int.negSucc 98080, Int.ofNat 25417, Int.ofNat 3415, Int.negSucc 7312, Int.ofNat 4463, Int.negSucc 1905,
    Int.ofNat 646, Int.negSucc 188, Int.ofNat 44, Int.negSucc 11, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2
]
]

private def st_LHB_cc0_p6 : List (List Int) := [
  [
    Int.negSucc 135528078468205, Int.ofNat 264063035926856, Int.negSucc 249324184014469, Int.ofNat 248307287130586, Int.negSucc 288429243868470, Int.ofNat 367618388191267, Int.negSucc 432664516959913, Int.ofNat 423000847095510,
    Int.negSucc 323610411211908, Int.ofNat 186155188479696, Int.negSucc 68418654951722, Int.ofNat 3958125778634, Int.ofNat 19694490188577, Int.negSucc 17725846563928, Int.ofNat 8378894423862, Int.ofNat 5198431039412,
    Int.negSucc 18702210373389, Int.ofNat 29729519856930, Int.negSucc 38020430769548, Int.ofNat 38370984066571, Int.negSucc 33359654174505, Int.ofNat 20126835246347, Int.negSucc 2790065355777, Int.negSucc 14331058750176,
    Int.ofNat 28022312354293, Int.negSucc 31065644975249, Int.ofNat 24080270511646, Int.negSucc 8952764738007, Int.negSucc 9046995481332, Int.ofNat 19733677266267, Int.negSucc 19505518859765, Int.ofNat 9813935810261,
    Int.ofNat 3763067344330, Int.negSucc 10891524400868, Int.ofNat 7777498575855, Int.negSucc 1112642338764, Int.negSucc 2323784892710, Int.ofNat 2100297461079, Int.negSucc 813224069733, Int.ofNat 20635535367,
    Int.ofNat 175488647713, Int.negSucc 123638145555, Int.ofNat 54645020668, Int.negSucc 18037676041, Int.ofNat 4891376936, Int.negSucc 1133224574, Int.ofNat 169755843, Int.ofNat 27265576,
    Int.negSucc 17279978, Int.negSucc 11534371, Int.ofNat 13572322, Int.negSucc 3382760, Int.negSucc 2633660, Int.ofNat 2606526, Int.negSucc 776851, Int.negSucc 263597,
    Int.ofNat 383920, Int.negSucc 189857, Int.ofNat 37651, Int.ofNat 16887, Int.negSucc 20371, Int.ofNat 11645, Int.negSucc 4903, Int.ofNat 1677,
    Int.negSucc 489, Int.ofNat 122, Int.negSucc 29, Int.ofNat 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 91367292985387, Int.negSucc 228428602057115, Int.ofNat 359088757282724, Int.negSucc 510840316348163, Int.ofNat 554711253832633, Int.negSucc 383706927360077, Int.ofNat 48465825408932, Int.ofNat 269690673282548,
    Int.negSucc 407927070149601, Int.ofNat 354738387563936, Int.negSucc 211535062755540, Int.ofNat 84707798680548, Int.negSucc 12684422718370, Int.negSucc 17085618004325, Int.ofNat 26537774492061, Int.negSucc 29269102613013,
    Int.ofNat 26949368539607, Int.negSucc 22059780651667, Int.ofNat 13232265706694, Int.negSucc 2688295767867, Int.negSucc 8252271834149, Int.ofNat 17748500789558, Int.negSucc 22389267931000, Int.ofNat 21988584111860,
    Int.negSucc 15337164748478, Int.ofNat 4615089934071, Int.ofNat 6206936504637, Int.negSucc 14080279828065, Int.ofNat 15203260275739, Int.negSucc 9709521613292, Int.ofNat 1317666368741, Int.ofNat 5967985435807,
    Int.negSucc 8086623679924, Int.ofNat 4611763027764, Int.ofNat 62489227707, Int.negSucc 2118326520818, Int.ofNat 1665029276529, Int.negSucc 593306189110, Int.negSucc 25699497064, Int.ofNat 166429008973,
    Int.negSucc 112700247101, Int.ofNat 49875095828, Int.negSucc 16723644889, Int.ofNat 4626921055, Int.negSucc 1061117200, Int.ofNat 130012125, Int.ofNat 36513968, Int.negSucc 6024952,
    Int.negSucc 22184608, Int.ofNat 14992843, Int.negSucc 32497, Int.negSucc 5032465, Int.ofNat 2787658, Int.negSucc 76673, Int.negSucc 738662, Int.ofNat 460907,
    Int.negSucc 98693, Int.negSucc 44991, Int.ofNat 49685, Int.negSucc 22904, Int.ofNat 5716, Int.ofNat 96, Int.negSucc 898, Int.ofNat 533,
    Int.negSucc 214, Int.ofNat 65, Int.negSucc 19, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 49866211307458, Int.negSucc 73923477289422, Int.ofNat 4549666975046, Int.ofNat 67673067895718, Int.negSucc 65230894914053, Int.negSucc 58266123519154, Int.ofNat 249700444331782, Int.negSucc 387308299255271,
    Int.ofNat 390001960883296, Int.negSucc 281370585431732, Int.ofNat 145450421816290, Int.negSucc 48409912651582, Int.ofNat 2178595025415, Int.ofNat 10474350662891, Int.negSucc 9717077605222, Int.ofNat 4237780246355,
    Int.ofNat 2170227959551, Int.negSucc 8458640833119, Int.ofNat 13724136782487, Int.negSucc 16548099416656, Int.ofNat 16804267489755, Int.negSucc 13568816470456, Int.ofNat 7780992474285, Int.negSucc 595538086042,
    Int.negSucc 6335185627001, Int.ofNat 10565568746921, Int.negSucc 11204514303359, Int.ofNat 8018314705447, Int.negSucc 2337537591549, Int.negSucc 2938370789081, Int.ofNat 5767783703878, Int.negSucc 5245496357638,
    Int.ofNat 2198459073525, Int.ofNat 771797548919, Int.negSucc 1795649655883, Int.ofNat 1237702708181, Int.negSucc 391501383882, Int.negSucc 62528261864, Int.ofNat 152362199188, Int.negSucc 99043401123,
    Int.ofNat 43806334206, Int.negSucc 14876250471, Int.ofNat 4172285186, Int.negSucc 942272262, Int.ofNat 90459848, Int.ofNat 40056455, Int.ofNat 8835936, Int.negSucc 35094494,
    Int.ofNat 16385045, Int.ofNat 5365899, Int.negSucc 9319407, Int.ofNat 3378093, Int.ofNat 1211673, Int.negSucc 1822640, Int.ofNat 757322, Int.ofNat 45756,
    Int.negSucc 237236, Int.ofNat 147279, Int.negSucc 43267, Int.negSucc 3524, Int.ofNat 11928, Int.negSucc 8019, Int.ofNat 3686, Int.negSucc 1351,
    Int.ofNat 413, Int.negSucc 111, Int.ofNat 24, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 74926534115131, Int.ofNat 167632183154734, Int.negSucc 219432414374457, Int.ofNat 284663170431101, Int.negSucc 314808818964493, Int.ofNat 263583066161029, Int.negSucc 138046055390743, Int.negSucc 104391926968,
    Int.ofNat 84789634689266, Int.negSucc 98007031275490, Int.ofNat 67354905454244, Int.negSucc 30796625944424, Int.ofNat 6838789551515, Int.ofNat 4517270331917, Int.negSucc 9429960572893, Int.ofNat 11848338758147,
    Int.negSucc 12597990535908, Int.ofNat 12005014145301, Int.negSucc 9706812297865, Int.ofNat 6150216931185, Int.negSucc 1685778688143, Int.negSucc 2885235883488, Int.ofNat 6474406561024, Int.negSucc 8435318286660,
    Int.ofNat 8075964882553, Int.negSucc 5631308332273, Int.ofNat 1980018677473, Int.ofNat 1734892008250, Int.negSucc 4040748025291, Int.ofNat 4301039846430, Int.negSucc 2831900718889, Int.ofNat 592234856029,
    Int.ofNat 1066496430402, Int.negSucc 1409667423258, Int.ofNat 853850751477, Int.negSucc 223750009916, Int.negSucc 86519016700, Int.ofNat 134329183351, Int.negSucc 83836771411, Int.ofNat 36991495085,
    Int.negSucc 12688729616, Int.ofNat 3581477960, Int.negSucc 788077904, Int.ofNat 64631714, Int.ofNat 23352118, Int.ofNat 26765464, Int.negSucc 38337037, Int.ofNat 9838122,
    Int.ofNat 11367278, Int.negSucc 10584336, Int.ofNat 1832307, Int.ofNat 2706267, Int.negSucc 2278424, Int.ofNat 581393, Int.ofNat 295869, Int.negSucc 353443,
    Int.ofNat 160299, Int.negSucc 24590, Int.negSucc 18610, Int.ofNat 18086, Int.negSucc 9271, Int.ofNat 3462, Int.negSucc 1016, Int.ofNat 233,
    Int.negSucc 41, Int.ofNat 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 9717674532322, Int.negSucc 5404509248777, Int.ofNat 74311805933678, Int.negSucc 152632895234479, Int.ofNat 168515206899527, Int.negSucc 70602082084368, Int.negSucc 105323820942979, Int.ofNat 253600722531978,
    Int.negSucc 292756398442580, Int.ofNat 228752106540173, Int.negSucc 128015787081943, Int.ofNat 49183126632270, Int.negSucc 8767055959510, Int.negSucc 4950953487538, Int.ofNat 7267700087858, Int.negSucc 5927056334214,
    Int.ofNat 3543664909116, Int.negSucc 743689288015, Int.negSucc 2045492772643, Int.ofNat 4377395616063, Int.negSucc 5914926637032, Int.ofNat 6246080917462, Int.negSucc 5359971941701, Int.ofNat 3426522991538,
    Int.negSucc 912805358405, Int.negSucc 1418397054910, Int.ofNat 2986942990829, Int.negSucc 3341077553502, Int.ofNat 2527846436037, Int.negSucc 1092216677103, Int.negSucc 296747888670, Int.ofNat 1056410458411,
    Int.negSucc 1018383783918, Int.ofNat 537409490039, Int.negSucc 97848874670, Int.negSucc 97033919017, Int.ofNat 113788395687, Int.negSucc 68290673279, Int.ofNat 30006873342, Int.negSucc 10359098383,
    Int.ofNat 2934043679, Int.negSucc 638771724, Int.ofNat 52521464, Int.ofNat 5319565, Int.ofNat 40006024, Int.negSucc 37296857, Int.ofNat 106323, Int.ofNat 18643532,
    Int.negSucc 10521295, Int.negSucc 2074355, Int.ofNat 5464293, Int.negSucc 2472384, Int.negSucc 424805, Int.ofNat 1081886, Int.negSucc 555170, Int.ofNat 45036,
    Int.ofNat 121665, Int.negSucc 93282, Int.ofNat 34549, Int.negSucc 2994, Int.negSucc 5182, Int.ofNat 4291, Int.negSucc 2147, Int.ofNat 825,
    Int.negSucc 264, Int.ofNat 70, Int.negSucc 18, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 46939392837452, Int.negSucc 94081070942638, Int.ofNat 95601179623833, Int.negSucc 100704941165482, Int.ofNat 110454429117756, Int.negSucc 119972990061631, Int.ofNat 119142551126153, Int.negSucc 100942343524280,
    Int.ofNat 69506885493516, Int.negSucc 37124391013534, Int.ofNat 14327694332189, Int.negSucc 3287920386794, Int.ofNat 249190558970, Int.negSucc 655680561476, Int.ofNat 2011153863393, Int.negSucc 3393032513192,
    Int.ofNat 4466276576786, Int.negSucc 5077670632329, Int.ofNat 5070575378766, Int.negSucc 4435121324037, Int.ofNat 3214835940395, Int.negSucc 1599249280597, Int.negSucc 89268060501, Int.ofNat 1545901772622,
    Int.negSucc 2419853146745, Int.ofNat 2573518387591, Int.negSucc 2043411632800, Int.ofNat 1069873735765, Int.negSucc 60031042901, Int.negSucc 644452211998, Int.ofNat 869163315593, Int.negSucc 669473199610,
    Int.ofNat 298578337420, Int.negSucc 13960370756, Int.negSucc 95785301624, Int.ofNat 92444879227, Int.negSucc 53459440032, Int.ofNat 23362033978, Int.negSucc 8103455586, Int.ofNat 2297608021,
    Int.negSucc 501144639, Int.ofNat 53677035, Int.negSucc 11489857, Int.ofNat 39648963, Int.negSucc 27874876, Int.negSucc 6097536, Int.ofNat 18983190, Int.negSucc 8099192,
    Int.negSucc 4166985, Int.ofNat 6105142, Int.negSucc 2060603, Int.negSucc 1053531, Int.ofNat 1428572, Int.negSucc 589261, Int.negSucc 55868, Int.ofNat 215073,
    Int.negSucc 136483, Int.ofNat 41798, Int.ofNat 2977, Int.negSucc 11856, Int.ofNat 8308, Int.negSucc 3965, Int.ofNat 1500, Int.negSucc 478,
    Int.ofNat 129, Int.negSucc 33, Int.ofNat 5, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 5464580669875, Int.ofNat 25464486637348, Int.negSucc 66493281428237, Int.ofNat 115390376646559, Int.negSucc 131388932938982, Int.ofNat 82374550540530, Int.ofNat 16145572488865, Int.negSucc 107019635183923,
    Int.ofNat 141816281678168, Int.negSucc 118419540566672, Int.ofNat 70176242131762, Int.negSucc 29493095205254, Int.ofNat 7434964677278, Int.ofNat 910104348632, Int.negSucc 3186453718106, Int.ofNat 3540753043949,
    Int.negSucc 3257884477284, Int.ofNat 2614953383830, Int.negSucc 1710594181590, Int.ofNat 675188581008, Int.ofNat 349664799033, Int.negSucc 1162675080028, Int.ofNat 1641727865334, Int.negSucc 1696920463977,
    Int.ofNat 1359497194227, Int.negSucc 765724492012, Int.ofNat 104401159872, Int.ofNat 411763599875, Int.negSucc 655172415144, Int.ofNat 616373175293, Int.negSucc 391590175826, Int.ofNat 134989380486,
    Int.ofNat 33591911772, Int.negSucc 85968538890, Int.ofNat 71908297931, Int.negSucc 40179809238, Int.ofNat 17445451352, Int.negSucc 6067833579, Int.ofNat 1725430948, Int.negSucc 386009969,
    Int.ofNat 55016945, Int.negSucc 20539333, Int.ofNat 35393758, Int.negSucc 18660606, Int.negSucc 11288984, Int.ofNat 18033980, Int.negSucc 4288922, Int.negSucc 6549058,
    Int.ofNat 5705642, Int.negSucc 490720, Int.negSucc 1967126, Int.ofNat 1334458, Int.negSucc 117086, Int.negSucc 361232, Int.ofNat 259905, Int.negSucc 61314,
    Int.negSucc 30267, Int.ofNat 35440, Int.negSucc 16623, Int.ofNat 3480, Int.ofNat 1024, Int.negSucc 1383, Int.ofNat 783, Int.negSucc 325,
    Int.ofNat 106, Int.negSucc 32, Int.ofNat 6, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 14320086980107, Int.ofNat 23720458541353, Int.negSucc 10007993217032, Int.negSucc 5197208701208, Int.ofNat 6907976923474, Int.ofNat 14812103051522, Int.negSucc 50556625667199, Int.ofNat 76930459217070,
    Int.negSucc 77792830443560, Int.ofNat 57093759310874, Int.negSucc 30987566787350, Int.ofNat 12176202516567, Int.negSucc 3209709122847, Int.ofNat 551136508162, Int.negSucc 404692708125, Int.ofNat 902128174647,
    Int.negSucc 1434181800491, Int.ofNat 1856807041815, Int.negSucc 2091197559801, Int.ofNat 2119846428548, Int.negSucc 1923197166247, Int.ofNat 1534743493811, Int.negSucc 1015542650925, Int.ofNat 454404716489,
    Int.ofNat 45527768083, Int.negSucc 400974023986, Int.ofNat 565169694096, Int.negSucc 542153057355, Int.ofNat 392957482715, Int.negSucc 197318166546, Int.ofNat 35550947808, Int.ofNat 53761514407,
    Int.negSucc 71264214307, Int.ofNat 53487684626, Int.negSucc 28956112892, Int.ofNat 12484053870, Int.negSucc 4356895487, Int.ofNat 1244358635, Int.negSucc 289318857, Int.ofNat 57577174,
    Int.negSucc 25185147, Int.ofNat 25847606, Int.negSucc 10268764, Int.negSucc 11750832, Int.ofNat 15996575, Int.negSucc 3546430, Int.negSucc 6771908, Int.ofNat 6140710,
    Int.negSucc 649565, Int.negSucc 2265760, Int.ofNat 1664980, Int.negSucc 181500, Int.negSucc 476009, Int.ofNat 365114, Int.negSucc 87543, Int.negSucc 51129,
    Int.ofNat 59919, Int.negSucc 28282, Int.ofNat 5058, Int.ofNat 3080, Int.negSucc 3460, Int.ofNat 1983, Int.negSucc 851, Int.ofNat 296,
    Int.negSucc 91, Int.ofNat 21, Int.negSucc 7, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LHB_cc0_p7 : List (List Int) := [
  [
    Int.ofNat 8085537097887, Int.negSucc 20090378625260, Int.ofNat 31410278019518, Int.negSucc 45858235437565, Int.ofNat 53106414158330, Int.negSucc 43655705613128, Int.ofNat 19082624195286, Int.ofNat 7563731573859,
    Int.negSucc 22943749428020, Int.ofNat 23748167843220, Int.negSucc 16168895587104, Int.ofNat 7991170093929, Int.negSucc 2863730142403, Int.ofNat 505315498546, Int.ofNat 509628809817, Int.negSucc 1051524376165,
    Int.ofNat 1390101477251, Int.negSucc 1551413711030, Int.ofNat 1536572536576, Int.negSucc 1351484034719, Int.ofNat 1034107506252, Int.negSucc 644928616125, Int.ofNat 254881903424, Int.ofNat 66669761039,
    Int.negSucc 270469738803, Int.ofNat 342520023276, Int.negSucc 299447996123, Int.ofNat 192330791063, Int.negSucc 72204716515, Int.negSucc 14930673388, Int.ofNat 55314969895, Int.negSucc 55060026886,
    Int.ofNat 37995923067, Int.negSucc 19993909906, Int.ofNat 8559438925, Int.negSucc 3000161859, Int.ofNat 868426759, Int.negSucc 215170381, Int.ofNat 54913731, Int.negSucc 24061891,
    Int.ofNat 16052271, Int.negSucc 2043212, Int.negSucc 12671740, Int.ofNat 13031458, Int.negSucc 1271751, Int.negSucc 7251132, Int.ofNat 5781144, Int.negSucc 299948,
    Int.negSucc 2392994, Int.ofNat 1671165, Int.negSucc 179920, Int.negSucc 455775, Int.ofNat 345076, Int.negSucc 86047, Int.negSucc 38030, Int.ofNat 45353,
    Int.negSucc 19997, Int.ofNat 3057, Int.ofNat 1976, Int.negSucc 1813, Int.ofNat 824, Int.negSucc 253, Int.ofNat 45, Int.negSucc 1,
    Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2998577646235, Int.ofNat 8017856771183, Int.negSucc 13740090398982, Int.ofNat 20347954837843, Int.negSucc 21574810261200, Int.ofNat 12589646238350, Int.ofNat 3819934987793, Int.negSucc 18405240481427,
    Int.ofNat 23594131465954, Int.negSucc 19405237450321, Int.ofNat 11436936258317, Int.negSucc 4924927042553, Int.ofNat 1534326280161, Int.negSucc 367292633928, Int.ofNat 138237776846, Int.negSucc 161351809952,
    Int.ofNat 221284117390, Int.negSucc 273431278008, Int.ofNat 308392833073, Int.negSucc 324720190033, Int.ofNat 321110842633, Int.negSucc 296498919598, Int.ofNat 253942956658, Int.negSucc 196717359630,
    Int.ofNat 131858911216, Int.negSucc 67148989845, Int.ofNat 11713562727, Int.ofNat 28023856088, Int.negSucc 47839859701, Int.ofNat 50165391012, Int.negSucc 40045739770, Int.ofNat 25618669296,
    Int.negSucc 13239609959, Int.ofNat 5623887377, Int.negSucc 1987515258, Int.ofNat 589234022, Int.negSucc 156336384, Int.ofNat 47218111, Int.negSucc 18330661, Int.ofNat 5168139,
    Int.ofNat 4828999, Int.negSucc 11526319, Int.ofNat 9068220, Int.ofNat 1005383, Int.negSucc 7838239, Int.ofNat 5666515, Int.ofNat 286031, Int.negSucc 3134934,
    Int.ofNat 2043381, Int.negSucc 67266, Int.negSucc 736773, Int.ofNat 507636, Int.negSucc 93613, Int.negSucc 89912, Int.ofNat 83610, Int.negSucc 30974,
    Int.ofNat 241, Int.ofNat 6590, Int.negSucc 4278, Int.ofNat 1506, Int.negSucc 226, Int.negSucc 96, Int.ofNat 91, Int.negSucc 45,
    Int.ofNat 15, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 2540208105082, Int.ofNat 5127352599992, Int.negSucc 5369402941651, Int.ofNat 6112189977696, Int.negSucc 7577408167626, Int.ofNat 9342747940518, Int.negSucc 10253753241417, Int.ofNat 9329961191187,
    Int.negSucc 6739887604407, Int.ofNat 3698230036898, Int.negSucc 1398515598156, Int.ofNat 231510581603, Int.ofNat 110161960035, Int.negSucc 74953955242, Int.negSucc 64536525779, Int.ofNat 209939282378,
    Int.negSucc 330257177452, Int.ofNat 413854300449, Int.negSucc 454189202759, Int.ofNat 450176313575, Int.negSucc 405442029210, Int.ofNat 329998110814, Int.negSucc 237430757039, Int.ofNat 143423951052,
    Int.negSucc 61779898482, Int.ofNat 2270256598, Int.ofNat 31840383149, Int.negSucc 43378007882, Int.ofNat 39435691645, Int.negSucc 28364446558, Int.ofNat 16875125411, Int.negSucc 8429315303,
    Int.ofNat 3546601265, Int.negSucc 1267260943, Int.ofNat 388246842, Int.negSucc 108956137, Int.ofNat 33498349, Int.negSucc 9196296, Int.negSucc 3009349, Int.ofNat 8342425,
    Int.negSucc 8655081, Int.ofNat 3991386, Int.ofNat 3557956, Int.negSucc 7398746, Int.ofNat 4287513, Int.ofNat 1231793, Int.negSucc 3473979, Int.ofNat 1989987,
    Int.ofNat 159763, Int.negSucc 945316, Int.ofNat 594263, Int.negSucc 76663, Int.negSucc 138133, Int.ofNat 115060, Int.negSucc 39054, Int.negSucc 3062,
    Int.ofNat 11142, Int.negSucc 6706, Int.ofNat 2187, Int.negSucc 196, Int.negSucc 250, Int.ofNat 193, Int.negSucc 92, Int.ofNat 31,
    Int.negSucc 11, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 2135418661032, Int.negSucc 4239510988819, Int.ofNat 4142693972346, Int.negSucc 3970810243440, Int.ofNat 3682731752929, Int.negSucc 3207015756467, Int.ofNat 2498887492856, Int.negSucc 1636941977702,
    Int.ofNat 817344175178, Int.negSucc 231146617832, Int.negSucc 65412023887, Int.ofNat 144704337669, Int.negSucc 116793359376, Int.ofNat 53431580452, Int.ofNat 14665768461, Int.negSucc 77257734250,
    Int.ofNat 128300832688, Int.negSucc 163898962623, Int.ofNat 181244122302, Int.negSucc 179707643730, Int.ofNat 161032448576, Int.negSucc 129595084577, Int.ofNat 91303375355, Int.negSucc 52987497243,
    Int.ofNat 20511860218, Int.ofNat 2195995373, Int.negSucc 14160311678, Int.ofNat 16989842992, Int.negSucc 14168731969, Int.ofNat 9219526461, Int.negSucc 4873615682, Int.ofNat 2113039794,
    Int.negSucc 775878383, Int.ofNat 244957151, Int.negSucc 69680527, Int.ofNat 18295392, Int.negSucc 672650, Int.negSucc 6980854, Int.ofNat 7775624, Int.negSucc 4383750,
    Int.negSucc 577039, Int.ofNat 5032346, Int.negSucc 5886987, Int.ofNat 2276985, Int.ofNat 2117429, Int.negSucc 3363721, Int.ofNat 1596854, Int.ofNat 440200,
    Int.negSucc 1058927, Int.ofNat 599445, Int.negSucc 36391, Int.negSucc 178865, Int.ofNat 136430, Int.negSucc 42832, Int.negSucc 6923, Int.ofNat 15305,
    Int.negSucc 8857, Int.ofNat 2779, Int.negSucc 147, Int.negSucc 409, Int.ofNat 301, Int.negSucc 141, Int.ofNat 49, Int.negSucc 16,
    Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 543026855667, Int.ofNat 1061028400616, Int.negSucc 986570928180, Int.ofNat 866073587421, Int.negSucc 705026150255, Int.ofNat 515437546476, Int.negSucc 318938246829, Int.ofNat 146705471896,
    Int.negSucc 25109842179, Int.negSucc 38048646315, Int.ofNat 56228028338, Int.negSucc 49793402300, Int.ofNat 34110454526, Int.negSucc 15916943719, Int.negSucc 2029592892, Int.ofNat 18354881511,
    Int.negSucc 31732729295, Int.ofNat 41135630500, Int.negSucc 45803100801, Int.ofNat 45554514984, Int.negSucc 40857392916, Int.ofNat 32824634100, Int.negSucc 23018645318, Int.ofNat 13223505442,
    Int.negSucc 4972543860, Int.negSucc 728513969, Int.ofNat 3646171819, Int.negSucc 4230618485, Int.ofNat 3425104956, Int.negSucc 2134884644, Int.ofNat 1065649290, Int.negSucc 426663784,
    Int.ofNat 143323707, Int.negSucc 38862051, Int.ofNat 6201780, Int.ofNat 4052833, Int.negSucc 6629064, Int.ofNat 4424953, Int.negSucc 142114, Int.negSucc 3419214,
    Int.ofNat 4928822, Int.negSucc 3689303, Int.ofNat 295425, Int.ofNat 2622524, Int.negSucc 2852242, Int.ofNat 1006263, Int.ofNat 699380, Int.negSucc 1067035,
    Int.ofNat 531867, Int.ofNat 19944, Int.negSucc 208243, Int.ofNat 145827, Int.negSucc 41700, Int.negSucc 11219, Int.ofNat 18764, Int.negSucc 10519,
    Int.ofNat 3197, Int.negSucc 69, Int.negSucc 566, Int.ofNat 403, Int.negSucc 189, Int.ofNat 68, Int.negSucc 22, Int.ofNat 4,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 83857233591, Int.negSucc 161629768284, Int.ofNat 144067121070, Int.negSucc 117355385384, Int.ofNat 85034047377, Int.negSucc 51861495567, Int.ofNat 22808710437, Int.negSucc 1902221891,
    Int.negSucc 9658657186, Int.ofNat 13515619040, Int.negSucc 12849991249, Int.ofNat 10179122068, Int.negSucc 6848503654, Int.ofNat 3312488579, Int.ofNat 138332183, Int.negSucc 3283098152,
    Int.ofNat 5876277491, Int.negSucc 7708724835, Int.ofNat 8636064323, Int.negSucc 8619366880, Int.ofNat 7746725940, Int.negSucc 6227060388, Int.ofNat 4365413992, Int.negSucc 2502242218,
    Int.ofNat 934150449, Int.ofNat 145378116, Int.negSucc 692058999, Int.ofNat 794398127, Int.negSucc 635003980, Int.ofNat 386771996, Int.negSucc 185976105, Int.ofNat 68131641,
    Int.negSucc 17431631, Int.negSucc 243675, Int.ofNat 4356720, Int.negSucc 3535596, Int.ofNat 493058, Int.ofNat 2678806, Int.negSucc 4151760, Int.ofNat 3545651,
    Int.negSucc 1419049, Int.negSucc 1155310, Int.ofNat 2613504, Int.negSucc 2074631, Int.ofNat 377853, Int.ofNat 872793, Int.negSucc 975384, Int.ofNat 411849,
    Int.ofNat 81159, Int.negSucc 223194, Int.ofNat 143033, Int.negSucc 35946, Int.negSucc 15625, Int.ofNat 21259, Int.negSucc 11535, Int.ofNat 3384,
    Int.ofNat 47, Int.negSucc 711, Int.ofNat 495, Int.negSucc 233, Int.ofNat 84, Int.negSucc 27, Int.ofNat 6, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 9287812663, Int.ofNat 17651500328, Int.negSucc 15046764895, Int.ofNat 11274038934, Int.negSucc 7041192426, Int.ofNat 3130234500, Int.negSucc 145213454, Int.negSucc 1634705473,
    Int.ofNat 2349636536, Int.negSucc 2362227547, Int.ofNat 2040057026, Int.negSucc 1580080843, Int.ofNat 1066494494, Int.negSucc 529973911, Int.ofNat 5692557, Int.ofNat 473377719,
    Int.negSucc 870062023, Int.ofNat 1151040591, Int.negSucc 1295432587, Int.ofNat 1295915597, Int.negSucc 1165721116, Int.ofNat 936629172, Int.negSucc 655304746, Int.ofNat 373245450,
    Int.negSucc 136270492, Int.negSucc 25969670, Int.ofNat 106855923, Int.negSucc 119845352, Int.ofNat 93054516, Int.negSucc 53483830, Int.ofNat 22202063, Int.negSucc 4550968,
    Int.negSucc 1595936, Int.ofNat 1911606, Int.negSucc 10877, Int.negSucc 2192447, Int.ofNat 3506534, Int.negSucc 3222001, Int.ofNat 1630285, Int.ofNat 359200,
    Int.negSucc 1846258, Int.ofNat 2151144, Int.negSucc 1213426, Int.negSucc 151708, Int.ofNat 924368, Int.negSucc 806153, Int.ofNat 266296, Int.ofNat 135276,
    Int.negSucc 222285, Int.ofNat 129493, Int.negSucc 26662, Int.negSucc 19678, Int.ofNat 22612, Int.negSucc 11832, Int.ofNat 3318, Int.ofNat 200,
    Int.negSucc 838, Int.ofNat 570, Int.negSucc 269, Int.ofNat 98, Int.negSucc 32, Int.ofNat 6, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 786723826, Int.negSucc 1469840851, Int.ofNat 1184387287, Int.negSucc 788781512, Int.ofNat 375003955, Int.negSucc 29009603, Int.negSucc 199858020, Int.ofNat 307726364,
    Int.negSucc 327708379, Int.ofNat 299963274, Int.negSucc 251963882, Int.ofNat 194417799, Int.negSucc 131466047, Int.ofNat 66173031, Int.negSucc 2185693, Int.negSucc 56125217,
    Int.ofNat 104274333, Int.negSucc 138227015, Int.ofNat 155451271, Int.negSucc 155095064, Int.ofNat 138870110, Int.negSucc 110912796, Int.ofNat 76899850, Int.negSucc 43244719,
    Int.ofNat 15593172, Int.ofNat 2675556, Int.negSucc 10971470, Int.ofNat 11257983, Int.negSucc 7372433, Int.ofNat 2833962, Int.negSucc 125559, Int.negSucc 297226,
    Int.negSucc 833336, Int.ofNat 2184355, Int.negSucc 2934336, Int.ofNat 2710178, Int.negSucc 1539266, Int.negSucc 54487, Int.ofNat 1338198, Int.negSucc 1828263,
    Int.ofNat 1428779, Int.negSucc 443887, Int.negSucc 498089, Int.ofNat 853590, Int.negSucc 593256, Int.ofNat 122523, Int.ofNat 172636, Int.negSucc 206257,
    Int.ofNat 107999, Int.negSucc 15473, Int.negSucc 22867, Int.ofNat 22747, Int.negSucc 11423, Int.ofNat 3011, Int.ofNat 378, Int.negSucc 938,
    Int.ofNat 622, Int.negSucc 293, Int.ofNat 108, Int.negSucc 36, Int.ofNat 8, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHB_cc0_p8 : List (List Int) := [
  [
    Int.negSucc 51976457, Int.ofNat 94803659, Int.negSucc 70023631, Int.ofNat 37253850, Int.negSucc 5259867, Int.negSucc 18733318, Int.ofNat 32261592, Int.negSucc 36639559,
    Int.ofNat 35680695, Int.negSucc 32082406, Int.ofNat 27478030, Int.negSucc 21995921, Int.ofNat 16105032, Int.negSucc 9810092, Int.ofNat 3657609, Int.ofNat 2135137,
    Int.negSucc 7001045, Int.ofNat 10710585, Int.negSucc 12930254, Int.ofNat 13629537, Int.negSucc 12959696, Int.ofNat 11229207, Int.negSucc 8943471, Int.ofNat 6561624,
    Int.negSucc 4537388, Int.ofNat 3004049, Int.negSucc 1972347, Int.ofNat 1208789, Int.negSucc 425424, Int.negSucc 473667, Int.ofNat 1446316, Int.negSucc 2239221,
    Int.ofNat 2527112, Int.negSucc 2141652, Int.ofNat 1196050, Int.ofNat 9850, Int.negSucc 1046345, Int.ofNat 1528738, Int.negSucc 1344461, Int.ofNat 677349,
    Int.ofNat 113385, Int.negSucc 639818, Int.ofNat 690487, Int.negSucc 374275, Int.ofNat 2583, Int.ofNat 188092, Int.negSucc 178032, Int.ofNat 82139,
    Int.negSucc 4163, Int.negSucc 24767, Int.ofNat 21720, Int.negSucc 10407, Int.ofNat 2512, Int.ofNat 565, Int.negSucc 1005, Int.ofNat 651,
    Int.negSucc 305, Int.ofNat 114, Int.negSucc 38, Int.ofNat 9, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 1057623, Int.negSucc 1505187, Int.negSucc 361995, Int.ofNat 2567784, Int.negSucc 4732104, Int.ofNat 6068450, Int.negSucc 6861307, Int.ofNat 6916408,
    Int.negSucc 6887419, Int.ofNat 6465457, Int.negSucc 6113447, Int.ofNat 5381349, Int.negSucc 4681009, Int.ofNat 3638018, Int.negSucc 2602459, Int.ofNat 1362529,
    Int.negSucc 155954, Int.negSucc 1040364, Int.ofNat 2113452, Int.negSucc 2947673, Int.ofNat 3541111, Int.negSucc 3741774, Int.ofNat 3618977, Int.negSucc 3106560,
    Int.ofNat 2305122, Int.negSucc 1280952, Int.ofNat 171308, Int.ofNat 865404, Int.negSucc 1675966, Int.ofNat 2098611, Int.negSucc 2067684, Int.ofNat 1581657,
    Int.negSucc 763242, Int.negSucc 154063, Int.ofNat 906407, Int.negSucc 1278649, Int.ofNat 1178042, Int.negSucc 698507, Int.ofNat 79710, Int.ofNat 415506,
    Int.negSucc 609286, Int.ofNat 482033, Int.negSucc 181793, Int.negSucc 80459, Int.ofNat 181682, Int.negSucc 142155, Int.ofNat 55610, Int.ofNat 5687,
    Int.negSucc 25142, Int.ofNat 19710, Int.negSucc 8941, Int.ofNat 1892, Int.ofNat 740, Int.negSucc 1036, Int.ofNat 652, Int.negSucc 306,
    Int.ofNat 115, Int.negSucc 39, Int.ofNat 9, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 668506, Int.negSucc 1355117, Int.ofNat 1448087, Int.negSucc 1511822, Int.ofNat 1566694, Int.negSucc 1513441, Int.ofNat 1434017, Int.negSucc 1246348,
    Int.ofNat 1059234, Int.negSucc 765319, Int.ofNat 473434, Int.negSucc 77874, Int.negSucc 312832, Int.ofNat 770505, Int.negSucc 1201698, Int.ofNat 1621422,
    Int.negSucc 1966583, Int.ofNat 2194430, Int.negSucc 2282038, Int.ofNat 2164633, Int.negSucc 1864415, Int.ofNat 1353810, Int.negSucc 703277, Int.negSucc 34314,
    Int.ofNat 755013, Int.negSucc 1344015, Int.ofNat 1709956, Int.negSucc 1770466, Int.ofNat 1517231, Int.negSucc 994068, Int.ofNat 319319, Int.ofNat 354388,
    Int.negSucc 861396, Int.ofNat 1081392, Int.negSucc 979157, Int.ofNat 615823, Int.negSucc 137712, Int.negSucc 275990, Int.ofNat 491381, Int.negSucc 470414,
    Int.ofNat 275962, Int.negSucc 36941, Int.negSucc 123508, Int.ofNat 157854, Int.negSucc 103817, Int.ofNat 31582, Int.ofNat 12985, Int.negSucc 23990,
    Int.ofNat 16982, Int.negSucc 7218, Int.ofNat 1231, Int.ofNat 882, Int.negSucc 1027, Int.ofNat 630, Int.negSucc 294, Int.ofNat 110,
    Int.negSucc 38, Int.ofNat 9, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 742122, Int.negSucc 1470152, Int.ofNat 1546065, Int.negSucc 1591048, Int.ofNat 1730745, Int.negSucc 1824397, Int.ofNat 2010110, Int.negSucc 2120658,
    Int.ofNat 2310751, Int.negSucc 2392169, Int.ofNat 2528215, Int.negSucc 2524992, Int.ofNat 2537142, Int.negSucc 2393166, Int.ofNat 2219246, Int.negSucc 1899115,
    Int.ofNat 1517300, Int.negSucc 1035984, Int.ofNat 500170, Int.ofNat 50869, Int.negSucc 595282, Int.ofNat 1048871, Int.negSucc 1396792, Int.ofNat 1563683,
    Int.negSucc 1545759, Int.ofNat 1326300, Int.negSucc 938627, Int.ofNat 442059, Int.ofNat 81965, Int.negSucc 533258, Int.ofNat 828438, Int.negSucc 911029,
    Int.ofNat 776874, Int.negSucc 478881, Int.ofNat 113148, Int.ofNat 208935, Int.negSucc 396711, Int.ofNat 414614, Int.negSucc 292788, Int.ofNat 107859,
    Int.ofNat 53067, Int.negSucc 131848, Int.ofNat 123644, Int.negSucc 67806, Int.ofNat 12233, Int.ofNat 17254, Int.negSucc 21544, Int.ofNat 13862,
    Int.negSucc 5437, Int.ofNat 606, Int.ofNat 977, Int.negSucc 983, Int.ofNat 587, Int.negSucc 274, Int.ofNat 102, Int.negSucc 36,
    Int.ofNat 8, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 744299, Int.ofNat 1473162, Int.negSucc 1499736, Int.ofNat 1489466, Int.negSucc 1522687, Int.ofNat 1501932, Int.negSucc 1525071, Int.ofNat 1469729,
    Int.negSucc 1454594, Int.ofNat 1336705, Int.negSucc 1249272, Int.ofNat 1046029, Int.negSucc 859624, Int.ofNat 568387, Int.negSucc 284987, Int.negSucc 59147,
    Int.ofNat 387523, Int.negSucc 702710, Int.ofNat 970563, Int.negSucc 1144439, Int.ofNat 1227825, Int.negSucc 1169413, Int.ofNat 1000744, Int.negSucc 712556,
    Int.ofNat 355132, Int.ofNat 26246, Int.negSucc 376073, Int.ofNat 631408, Int.negSucc 758191, Int.ofNat 733281, Int.negSucc 574439, Int.ofNat 323293,
    Int.negSucc 45270, Int.negSucc 190678, Int.ofNat 330628, Int.negSucc 351761, Int.ofNat 269643, Int.negSucc 131313, Int.negSucc 5039, Int.ofNat 93301,
    Int.negSucc 115860, Int.ofNat 86540, Int.negSucc 37649, Int.negSucc 1436, Int.ofNat 18608, Int.negSucc 18208, Int.ofNat 10672, Int.negSucc 3764,
    Int.ofNat 74, Int.ofNat 1016, Int.negSucc 907, Int.ofNat 526, Int.negSucc 244, Int.ofNat 92, Int.negSucc 32, Int.ofNat 8,
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 103075, Int.ofNat 209095, Int.negSucc 245716, Int.ofNat 287388, Int.negSucc 360948, Int.ofNat 436751, Int.negSucc 540201, Int.ofNat 640358,
    Int.negSucc 760378, Int.ofNat 868070, Int.negSucc 983416, Int.ofNat 1073861, Int.negSucc 1155536, Int.ofNat 1197810, Int.negSucc 1213025, Int.ofNat 1176426,
    Int.negSucc 1097886, Int.ofNat 963685, Int.negSucc 784041, Int.ofNat 560954, Int.negSucc 308500, Int.ofNat 45543, Int.ofNat 208557, Int.negSucc 424405,
    Int.ofNat 582457, Int.negSucc 658416, Int.ofNat 645976, Int.negSucc 545189, Int.ofNat 376042, Int.negSucc 169359, Int.negSucc 34395, Int.ofNat 195652,
    Int.negSucc 285176, Int.ofNat 292591, Int.negSucc 229280, Int.ofNat 124657, Int.negSucc 16366, Int.negSucc 63003, Int.ofNat 96660, Int.negSucc 87317,
    Int.ofNat 52707, Int.negSucc 15187, Int.negSucc 9519, Int.ofNat 17612, Int.negSucc 14452, Int.ofNat 7695, Int.negSucc 2327, Int.negSucc 326,
    Int.ofNat 998, Int.negSucc 809, Int.ofNat 458, Int.negSucc 211, Int.ofNat 79, Int.negSucc 29, Int.ofNat 6, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 438758, Int.negSucc 872926, Int.ofNat 907908, Int.negSucc 929803, Int.ofNat 991027, Int.negSucc 1027915, Int.ofNat 1102102, Int.negSucc 1135028,
    Int.ofNat 1199133, Int.negSucc 1202999, Int.ofNat 1226351, Int.negSucc 1174582, Int.ofNat 1126454, Int.negSucc 1000507, Int.ofNat 864026, Int.negSucc 666395,
    Int.ofNat 454785, Int.negSucc 219289, Int.negSucc 15937, Int.ofNat 226563, Int.negSucc 407881, Int.ofNat 524326, Int.negSucc 584052, Int.ofNat 567267,
    Int.negSucc 490106, Int.ofNat 361248, Int.negSucc 202274, Int.ofNat 40595, Int.ofNat 101961, Int.negSucc 201587, Int.ofNat 247717, Int.negSucc 237913,
    Int.ofNat 182737, Int.negSucc 101700, Int.ofNat 18555, Int.ofNat 45537, Int.negSucc 78163, Int.ofNat 78601, Int.negSucc 56360, Int.ofNat 25976,
    Int.negSucc 605, Int.negSucc 12920, Int.ofNat 15059, Int.negSucc 10732, Int.ofNat 5132, Int.negSucc 1193, Int.negSucc 588, Int.ofNat 929,
    Int.negSucc 697, Int.ofNat 383, Int.negSucc 175, Int.ofNat 66, Int.negSucc 23, Int.ofNat 6, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 146958, Int.ofNat 290137, Int.negSucc 288944, Int.ofNat 278686, Int.negSucc 272393, Int.ofNat 252905, Int.negSucc 239570, Int.ofNat 207469,
    Int.negSucc 183599, Int.ofNat 136029, Int.negSucc 97794, Int.ofNat 34416, Int.ofNat 19582, Int.negSucc 93762, Int.ofNat 158373, Int.negSucc 230363,
    Int.ofNat 290332, Int.negSucc 339177, Int.ofNat 370342, Int.negSucc 373223, Int.ofNat 352666, Int.negSucc 298231, Int.ofNat 222099, Int.negSucc 125170,
    Int.ofNat 22083, Int.ofNat 74124, Int.negSucc 151866, Int.ofNat 197633, Int.negSucc 208964, Int.ofNat 185001, Int.negSucc 135142, Int.ofNat 71706,
    Int.negSucc 9658, Int.negSucc 38246, Int.ofNat 64224, Int.negSucc 67292, Int.ofNat 52768, Int.negSucc 29793, Int.ofNat 7692, Int.ofNat 7164,
    Int.negSucc 12961, Int.ofNat 11766, Int.negSucc 7401, Int.ofNat 3091, Int.negSucc 379, Int.negSucc 716, Int.ofNat 825, Int.negSucc 578,
    Int.ofNat 311, Int.negSucc 143, Int.ofNat 53, Int.negSucc 20, Int.ofNat 4, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_cc0_p9 : List (List Int) := [
  [
    Int.negSucc 154271, Int.ofNat 309154, Int.negSucc 330219, Int.ofNat 351112, Int.negSucc 391184, Int.ofNat 426930, Int.negSucc 478855, Int.ofNat 519797,
    Int.negSucc 571653, Int.ofNat 604295, Int.negSucc 640342, Int.ofNat 649414, Int.negSucc 653430, Int.ofNat 626331, Int.negSucc 587549, Int.ofNat 520375,
    Int.negSucc 440112, Int.ofNat 342358, Int.negSucc 237261, Int.ofNat 131213, Int.negSucc 29145, Int.negSucc 57763, Int.ofNat 128843, Int.negSucc 175316,
    Int.ofNat 199308, Int.negSucc 198584, Int.ofNat 177261, Int.negSucc 139512, Int.ofNat 91660, Int.negSucc 41528, Int.negSucc 3498, Int.ofNat 36740,
    Int.negSucc 54442, Int.ofNat 56348, Int.negSucc 45820, Int.ofNat 28560, Int.negSucc 10770, Int.negSucc 2779, Int.ofNat 9883, Int.negSucc 11026,
    Int.ofNat 8421, Int.negSucc 4673, Int.ofNat 1592, Int.ofNat 142, Int.negSucc 740, Int.ofNat 699, Int.negSucc 463, Int.ofNat 244,
    Int.negSucc 112, Int.ofNat 40, Int.negSucc 15, Int.ofNat 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 160028, Int.negSucc 319193, Int.ofNat 333583, Int.negSucc 344494, Int.ofNat 370588, Int.negSucc 388155, Int.ofNat 420150, Int.negSucc 436036,
    Int.ofNat 464007, Int.negSucc 467443, Int.ofNat 478539, Int.negSucc 458699, Int.ofNat 440769, Int.negSucc 391190, Int.ofNat 338861, Int.negSucc 262813,
    Int.ofNat 183734, Int.negSucc 97228, Int.ofNat 13525, Int.ofNat 58374, Int.negSucc 118020, Int.ofNat 152861, Int.negSucc 169029, Int.ofNat 160694,
    Int.negSucc 136289, Int.ofNat 99609, Int.negSucc 57719, Int.ofNat 18406, Int.ofNat 14541, Int.negSucc 36383, Int.ofNat 46849, Int.negSucc 46373,
    Int.ofNat 37695, Int.negSucc 24481, Int.ofNat 10675, Int.ofNat 485, Int.negSucc 7237, Int.ofNat 9444, Int.negSucc 8284, Int.ofNat 5488,
    Int.negSucc 2627, Int.ofNat 589, Int.ofNat 422, Int.negSucc 687, Int.ofNat 567, Int.negSucc 359, Int.ofNat 185, Int.negSucc 84,
    Int.ofNat 30, Int.negSucc 12, Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13357, Int.ofNat 25955, Int.negSucc 25602, Int.ofNat 23290, Int.negSucc 22160, Int.ofNat 17847, Int.negSucc 16021, Int.ofNat 9341,
    Int.negSucc 6507, Int.negSucc 2716, Int.ofNat 7228, Int.negSucc 18787, Int.ofNat 25643, Int.negSucc 38564, Int.ofNat 47571, Int.negSucc 59651,
    Int.ofNat 68697, Int.negSucc 76351, Int.ofNat 81099, Int.negSucc 80230, Int.ofNat 75829, Int.negSucc 64252, Int.ofNat 49156, Int.negSucc 29588,
    Int.ofNat 8887, Int.ofNat 10467, Int.negSucc 26601, Int.ofNat 36423, Int.negSucc 40092, Int.ofNat 37083, Int.negSucc 29422, Int.ofNat 19106,
    Int.negSucc 8655, Int.ofNat 44, Int.ofNat 5519, Int.negSucc 7824, Int.ofNat 7469, Int.negSucc 5554, Int.ofNat 3197, Int.negSucc 1228,
    Int.negSucc 5, Int.ofNat 525, Int.negSucc 587, Int.ofNat 441, Int.negSucc 269, Int.ofNat 135, Int.negSucc 61, Int.ofNat 21,
    Int.negSucc 10, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 82046, Int.ofNat 164392, Int.negSucc 172316, Int.ofNat 180199, Int.negSucc 194945, Int.ofNat 207758, Int.negSucc 225814, Int.ofNat 238977,
    Int.negSucc 254879, Int.ofNat 262403, Int.negSucc 269592, Int.ofNat 265467, Int.negSucc 258230, Int.ofNat 238813, Int.negSucc 215086, Int.ofNat 181682,
    Int.negSucc 145375, Int.ofNat 105241, Int.negSucc 65967, Int.ofNat 29930, Int.ofNat 1112, Int.negSucc 24112, Int.ofNat 40193, Int.negSucc 47919,
    Int.ofNat 49913, Int.negSucc 46616, Int.ofNat 40269, Int.negSucc 31957, Int.ofNat 22836, Int.negSucc 13889, Int.ofNat 5844, Int.ofNat 487,
    Int.negSucc 4638, Int.ofNat 6497, Int.negSucc 6437, Int.ofNat 5116, Int.negSucc 3298, Int.ofNat 1591, Int.negSucc 367, Int.negSucc 301,
    Int.ofNat 515, Int.negSucc 472, Int.ofNat 328, Int.negSucc 194, Int.ofNat 95, Int.negSucc 44, Int.ofNat 15, Int.negSucc 8,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77937, Int.negSucc 155949, Int.ofNat 162868, Int.negSucc 169128, Int.ofNat 181923, Int.negSucc 191719, Int.ofNat 207223, Int.negSucc 216193,
    Int.ofNat 229304, Int.negSucc 231925, Int.ofNat 236419, Int.negSucc 227417, Int.ofNat 217922, Int.negSucc 194644, Int.ofNat 169590, Int.negSucc 134511,
    Int.ofNat 98627, Int.negSucc 60157, Int.ofNat 24125, Int.ofNat 6268, Int.negSucc 30586, Int.ofNat 44606, Int.negSucc 51376, Int.ofNat 49290,
    Int.negSucc 42453, Int.ofNat 32271, Int.negSucc 21424, Int.ofNat 11884, Int.negSucc 4161, Int.negSucc 1024, Int.ofNat 4170, Int.negSucc 5473,
    Int.ofNat 5408, Int.negSucc 4438, Int.ofNat 3048, Int.negSucc 1673, Int.ofNat 586, Int.ofNat 90, Int.negSucc 399, Int.ofNat 442,
    Int.negSucc 358, Int.ofNat 234, Int.negSucc 135, Int.ofNat 65, Int.negSucc 30, Int.ofNat 10, Int.negSucc 5, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29928, Int.ofNat 59863, Int.negSucc 62617, Int.ofNat 64958, Int.negSucc 70112, Int.ofNat 73625, Int.negSucc 79944, Int.ofNat 82799,
    Int.negSucc 88183, Int.ofNat 88122, Int.negSucc 89931, Int.ofNat 84878, Int.negSucc 80794, Int.ofNat 69877, Int.negSucc 59252, Int.ofNat 43870,
    Int.negSucc 28906, Int.ofNat 13028, Int.ofNat 1352, Int.negSucc 12599, Int.ofNat 21034, Int.negSucc 24318, Int.ofNat 24531, Int.negSucc 20800,
    Int.ofNat 15419, Int.negSucc 9260, Int.ofNat 3521, Int.ofNat 652, Int.negSucc 3394, Int.ofNat 4432, Int.negSucc 4419, Int.ofNat 3662,
    Int.negSucc 2609, Int.ofNat 1532, Int.negSucc 648, Int.ofNat 37, Int.ofNat 281, Int.negSucc 384, Int.ofNat 347, Int.negSucc 258,
    Int.ofNat 161, Int.negSucc 91, Int.ofNat 42, Int.negSucc 20, Int.ofNat 6, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8197, Int.ofNat 16405, Int.negSucc 16787, Int.ofNat 17225, Int.negSucc 17833, Int.ofNat 18584, Int.negSucc 19148, Int.ofNat 19965,
    Int.negSucc 20170, Int.ofNat 20715, Int.negSucc 20292, Int.ofNat 20228, Int.negSucc 19061, Int.ofNat 18180, Int.negSucc 16374, Int.ofNat 14704,
    Int.negSucc 12542, Int.ofNat 10348, Int.negSucc 8160, Int.ofNat 5834, Int.negSucc 3835, Int.ofNat 1743, Int.negSucc 47, Int.negSucc 1523,
    Int.ofNat 2744, Int.negSucc 3556, Int.ofNat 4027, Int.negSucc 3971, Int.ofNat 3605, Int.negSucc 2903, Int.ofNat 2082, Int.negSucc 1268,
    Int.ofNat 579, Int.negSucc 89, Int.negSucc 201, Int.ofNat 315, Int.negSucc 318, Int.ofNat 252, Int.negSucc 176, Int.ofNat 105,
    Int.negSucc 59, Int.ofNat 26, Int.negSucc 13, Int.ofNat 4, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21539, Int.negSucc 43119, Int.ofNat 44609, Int.negSucc 46027, Int.ofNat 48720, Int.negSucc 50890, Int.ofNat 53974, Int.negSucc 55849,
    Int.ofNat 58106, Int.negSucc 58379, Int.ofNat 58425, Int.negSucc 55902, Int.ofNat 52683, Int.negSucc 46865, Int.ofNat 40305, Int.negSucc 31937,
    Int.ofNat 23379, Int.negSucc 14531, Int.ofNat 6467, Int.ofNat 271, Int.negSucc 5410, Int.ofNat 8407, Int.negSucc 9764, Int.ofNat 9409,
    Int.negSucc 8186, Int.ofNat 6391, Int.negSucc 4615, Int.ofNat 3076, Int.negSucc 1894, Int.ofNat 1052, Int.negSucc 465, Int.ofNat 74,
    Int.ofNat 154, Int.negSucc 263, Int.ofNat 273, Int.negSucc 236, Int.ofNat 172, Int.negSucc 115, Int.ofNat 65, Int.negSucc 37,
    Int.ofNat 15, Int.negSucc 8, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_cc0_M : List (List Int) := st_LHB_cc0_p0 ++ st_LHB_cc0_p1 ++ st_LHB_cc0_p2 ++ st_LHB_cc0_p3 ++ st_LHB_cc0_p4 ++ st_LHB_cc0_p5 ++ st_LHB_cc0_p6 ++ st_LHB_cc0_p7 ++ st_LHB_cc0_p8 ++ st_LHB_cc0_p9
def st_LHB_cc0 : List (List Int) × Nat := (st_LHB_cc0_M, 35623298449602905626)
private theorem cert_LHB_cc0_join :
    bTube2DEq (bsSum4IntTube2D st_LHB_ccc0 st_LHB_ccc1 st_LHB_ccc2 st_LHB_ccc3) st_LHB_cc0 = true := by decide +kernel

theorem cert_LHB_cc0 :
    bTube2DEq (fStageC2Half false 0 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_cc0 = true := by
  unfold fStageC2Half
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LHB_ccc0, eq_of_bTube2DEq cert_LHB_ccc1, eq_of_bTube2DEq cert_LHB_ccc2, eq_of_bTube2DEq cert_LHB_ccc3]
  exact cert_LHB_cc0_join

end TruthMines.UnconditionalPrimeGaps
