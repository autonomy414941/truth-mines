import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc4_p0 : List (List Int) := [
  [
    Int.negSucc 60100726314529, Int.ofNat 115177408222442, Int.negSucc 101089261949999, Int.ofNat 80627782715661, Int.negSucc 57484840507888, Int.ofNat 35418596043232, Int.negSucc 17371002092558, Int.ofNat 4897825985106,
    Int.ofNat 1945002326351, Int.negSucc 4276402210445, Int.ofNat 3797010389030, Int.negSucc 2168934915395, Int.ofNat 581631273094, Int.ofNat 397262486075, Int.negSucc 716977444677, Int.ofNat 607419462926,
    Int.negSucc 347294042025, Int.ofNat 124717964808, Int.negSucc 5650278640, Int.negSucc 27615934759, Int.ofNat 19981669235, Int.negSucc 6040153331, Int.negSucc 890066728, Int.ofNat 1406437418,
    Int.negSucc 128411370, Int.negSucc 453666636, Int.ofNat 227098866, Int.ofNat 97556779, Int.negSucc 102083433, Int.ofNat 26471542, Int.ofNat 48438978, Int.ofNat 13916098,
    Int.negSucc 59270558, Int.ofNat 30564180, Int.ofNat 4589491, Int.negSucc 88655262, Int.ofNat 83440834, Int.negSucc 59692677, Int.negSucc 1982567, Int.ofNat 80717012,
    Int.negSucc 117384613, Int.ofNat 86486598, Int.ofNat 208633, Int.negSucc 90602488, Int.ofNat 152141750, Int.negSucc 47963861, Int.negSucc 93088518, Int.ofNat 67882794,
    Int.negSucc 114885619, Int.negSucc 96712615, Int.ofNat 203834696, Int.ofNat 182392064, Int.negSucc 69159750, Int.negSucc 100227589, Int.negSucc 8016779, Int.negSucc 6135702,
    Int.negSucc 23688272, Int.ofNat 15590130, Int.ofNat 45023159, Int.ofNat 16687962, Int.negSucc 22012807, Int.negSucc 25083109, Int.negSucc 6505977, Int.ofNat 7707785,
    Int.ofNat 11067878, Int.ofNat 5775810, Int.negSucc 860074, Int.negSucc 2969376, Int.negSucc 2474039, Int.negSucc 1390731, Int.negSucc 149030, Int.ofNat 245857,
    Int.ofNat 220873, Int.ofNat 176752, Int.ofNat 55491, Int.ofNat 18169, Int.ofNat 3041, Int.negSucc 3794, Int.negSucc 646, Int.negSucc 1196
],
  [
    Int.ofNat 22626773913058, Int.negSucc 43133123264188, Int.ofNat 37198055270531, Int.negSucc 28617541040678, Int.ofNat 19006499871449, Int.negSucc 10018372850666, Int.ofNat 2946441981846, Int.ofNat 1550051089985,
    Int.negSucc 3512058901385, Int.ofNat 3534635020788, Int.negSucc 2477299839718, Int.ofNat 1153422522266, Int.negSucc 109802637851, Int.negSucc 441780011812, Int.ofNat 557364948246, Int.negSucc 422634476934,
    Int.ofNat 223066232496, Int.negSucc 70898659356, Int.negSucc 3468420586, Int.ofNat 20147799762, Int.negSucc 12400020713, Int.ofNat 2701800670, Int.ofNat 1159623009, Int.negSucc 980337482,
    Int.negSucc 95270020, Int.ofNat 365512730, Int.negSucc 73973965, Int.negSucc 127117826, Int.ofNat 163497870, Int.ofNat 38797849, Int.negSucc 67983193, Int.ofNat 107091755,
    Int.negSucc 71480604, Int.ofNat 1037878, Int.ofNat 7465955, Int.negSucc 138863429, Int.ofNat 145981294, Int.negSucc 132205798, Int.ofNat 17878056, Int.ofNat 154026056,
    Int.negSucc 241076722, Int.ofNat 180621633, Int.negSucc 61436, Int.negSucc 183761843, Int.ofNat 303668179, Int.negSucc 93528997, Int.negSucc 188254203, Int.ofNat 132841331,
    Int.negSucc 225050677, Int.negSucc 193161860, Int.ofNat 406751142, Int.ofNat 368998486, Int.negSucc 143803951, Int.negSucc 203131050, Int.negSucc 9562849, Int.negSucc 15610245,
    Int.negSucc 49211577, Int.ofNat 37117166, Int.ofNat 87186389, Int.ofNat 30317893, Int.negSucc 40114003, Int.negSucc 51159774, Int.negSucc 15018037, Int.ofNat 17871561,
    Int.ofNat 21947900, Int.ofNat 10192996, Int.negSucc 763653, Int.negSucc 6040343, Int.negSucc 5385453, Int.negSucc 2361745, Int.negSucc 417526, Int.ofNat 437269,
    Int.ofNat 539878, Int.ofNat 288304, Int.ofNat 132722, Int.ofNat 35547, Int.ofNat 164, Int.negSucc 2704, Int.negSucc 4003, Int.negSucc 1191
],
  [
    Int.ofNat 112840738393913, Int.negSucc 216258398591076, Int.ofNat 189866234930728, Int.negSucc 151617838053515, Int.ofNat 108477846750291, Int.negSucc 67457397182916, Int.ofNat 33958931985501, Int.negSucc 10758267948343,
    Int.negSucc 2133192828639, Int.ofNat 6810445530933, Int.negSucc 6364166793287, Int.ofNat 3769589780165, Int.negSucc 1137032668453, Int.negSucc 522042083931, Int.ofNat 1094596951546, Int.negSucc 950603047558,
    Int.ofNat 547538231539, Int.negSucc 195909694849, Int.ofNat 6481848593, Int.ofNat 46405159070, Int.negSucc 33966952319, Int.ofNat 10972693967, Int.ofNat 663997665, Int.negSucc 2088086192,
    Int.ofNat 222275128, Int.ofNat 631247676, Int.negSucc 264879751, Int.negSucc 172488817, Int.ofNat 271618537, Int.ofNat 3641895, Int.negSucc 93645852, Int.ofNat 128250103,
    Int.negSucc 69117954, Int.negSucc 4866769, Int.negSucc 1839643, Int.negSucc 119503097, Int.ofNat 133652649, Int.negSucc 134765992, Int.ofNat 30083971, Int.ofNat 140497124,
    Int.negSucc 233776520, Int.ofNat 181415375, Int.negSucc 4039228, Int.negSucc 176952511, Int.ofNat 300195883, Int.negSucc 97631728, Int.negSucc 187863581, Int.ofNat 131094385,
    Int.negSucc 226398231, Int.negSucc 183942468, Int.ofNat 414192512, Int.ofNat 362685895, Int.negSucc 153043594, Int.negSucc 201783529, Int.negSucc 5400533, Int.negSucc 17337039,
    Int.negSucc 48721232, Int.ofNat 40320172, Int.ofNat 85976051, Int.ofNat 28346603, Int.negSucc 39936444, Int.negSucc 51437402, Int.negSucc 14609175, Int.ofNat 19008488,
    Int.ofNat 21631819, Int.ofNat 9662485, Int.negSucc 619071, Int.negSucc 6195912, Int.negSucc 5431247, Int.negSucc 2183969, Int.negSucc 453734, Int.ofNat 452215,
    Int.ofNat 559519, Int.ofNat 263489, Int.ofNat 141579, Int.ofNat 30185, Int.ofNat 381, Int.negSucc 2362, Int.negSucc 4378, Int.negSucc 944
],
  [
    Int.negSucc 71093640373336, Int.ofNat 135015403307446, Int.negSucc 115112305932506, Int.ofNat 86824913661917, Int.negSucc 55936710634475, Int.ofNat 28026048741775, Int.negSucc 7041421093911, Int.negSucc 5455393208197,
    Int.ofNat 10212327257028, Int.negSucc 9526264307563, Int.ofNat 6181676018885, Int.negSucc 2513086900854, Int.negSucc 111201842372, Int.ofNat 1319769642935, Int.negSucc 1420213298590, Int.ofNat 971083808488,
    Int.negSucc 447325395382, Int.ofNat 94234899964, Int.ofNat 52391538698, Int.negSucc 66235050000, Int.ofNat 33836335633, Int.negSucc 6523631582, Int.negSucc 3306982742, Int.ofNat 2417185949,
    Int.ofNat 122959354, Int.negSucc 858439511, Int.ofNat 318079659, Int.ofNat 194354731, Int.negSucc 109850769, Int.negSucc 20922078, Int.ofNat 111367141, Int.ofNat 36440312,
    Int.negSucc 131573633, Int.ofNat 79412020, Int.negSucc 24157258, Int.negSucc 135395594, Int.ofNat 140018482, Int.negSucc 120889450, Int.ofNat 21427517, Int.ofNat 123932206,
    Int.negSucc 207982465, Int.ofNat 169508987, Int.negSucc 9635548, Int.negSucc 158986169, Int.ofNat 292821826, Int.negSucc 109510672, Int.negSucc 184312795, Int.ofNat 132358172,
    Int.negSucc 237200224, Int.negSucc 163193661, Int.ofNat 431772666, Int.ofNat 340025721, Int.negSucc 162711509, Int.negSucc 194323518, Int.negSucc 8028850, Int.negSucc 14226652,
    Int.negSucc 45296180, Int.ofNat 36932806, Int.ofNat 89458191, Int.ofNat 28212071, Int.negSucc 46658664, Int.negSucc 49167744, Int.negSucc 10748924, Int.ofNat 16865559,
    Int.ofNat 21884488, Int.ofNat 10625499, Int.negSucc 2197961, Int.negSucc 6057132, Int.negSucc 4878354, Int.negSucc 2591484, Int.negSucc 204855, Int.ofNat 503257,
    Int.ofNat 449836, Int.ofNat 336419, Int.ofNat 102272, Int.ofNat 35217, Int.ofNat 2690, Int.negSucc 6340, Int.negSucc 1891, Int.negSucc 2038
],
  [
    Int.negSucc 77403906334097, Int.ofNat 149475541354849, Int.negSucc 134348350882221, Int.ofNat 111849733817975, Int.negSucc 85437595130143, Int.ofNat 58868554193826, Int.negSucc 35420309716040, Int.ofNat 17275363008491,
    Int.negSucc 5226763050538, Int.negSucc 1227866650521, Int.ofNat 3472838307398, Int.negSucc 3209816084965, Int.ofNat 1947872548325, Int.negSucc 696687277201, Int.negSucc 89704763804, Int.ofNat 378918996946,
    Int.negSucc 348305250463, Int.ofNat 201967738979, Int.negSucc 72248592095, Int.ofNat 3771878458, Int.ofNat 14328119194, Int.negSucc 9770507903, Int.ofNat 2284788902, Int.ofNat 879923553,
    Int.negSucc 808635409, Int.negSucc 26767710, Int.ofNat 344472275, Int.negSucc 164886002, Int.ofNat 60252179, Int.ofNat 34290122, Int.ofNat 28041883, Int.ofNat 34042390,
    Int.negSucc 91622793, Int.ofNat 75083183, Int.negSucc 67274216, Int.negSucc 83994326, Int.ofNat 119099511, Int.negSucc 133543912, Int.ofNat 48199172, Int.ofNat 96663695,
    Int.negSucc 191564234, Int.ofNat 168288771, Int.negSucc 16032128, Int.negSucc 142248998, Int.ofNat 281316098, Int.negSucc 117714804, Int.negSucc 181792947, Int.ofNat 126095284,
    Int.negSucc 238949556, Int.negSucc 139072650, Int.ofNat 445519713, Int.ofNat 323245311, Int.negSucc 181503017, Int.negSucc 191181151, Int.ofNat 1245624, Int.negSucc 17298744,
    Int.negSucc 45066306, Int.ofNat 44352202, Int.ofNat 87401629, Int.ofNat 22590842, Int.negSucc 46278608, Int.negSucc 48762675, Int.negSucc 10216581, Int.ofNat 19132136,
    Int.ofNat 21546151, Int.ofNat 9248956, Int.negSucc 2008165, Int.negSucc 6213212, Int.negSucc 5029221, Int.negSucc 2228208, Int.negSucc 229212, Int.ofNat 505012,
    Int.ofNat 494760, Int.ofNat 289540, Int.ofNat 113573, Int.ofNat 27754, Int.ofNat 1744, Int.negSucc 5385, Int.negSucc 2555, Int.negSucc 1634
],
  [
    Int.ofNat 96012852164541, Int.negSucc 182977578575905, Int.ofNat 157744137829335, Int.negSucc 121514380397911, Int.ofNat 81305297535141, Int.negSucc 44077868232335, Int.ofNat 15026797820156, Int.ofNat 3438144136254,
    Int.negSucc 11766332382329, Int.ofNat 12498336123293, Int.negSucc 9040201873494, Int.ofNat 4477842611809, Int.negSucc 822597870657, Int.negSucc 1161046739841, Int.ofNat 1657210048199, Int.negSucc 1292090911243,
    Int.ofNat 685770122966, Int.negSucc 213085102058, Int.negSucc 19752152887, Int.ofNat 71656085632, Int.negSucc 45329938230, Int.ofNat 12226095874, Int.ofNat 2566559009, Int.negSucc 3288371967,
    Int.ofNat 258843096, Int.ofNat 953573577, Int.negSucc 354281412, Int.negSucc 315995346, Int.ofNat 445898912, Int.negSucc 94762750, Int.negSucc 66365499, Int.ofNat 115355915,
    Int.negSucc 82934575, Int.ofNat 47484014, Int.negSucc 91591469, Int.negSucc 19455880, Int.ofNat 74762394, Int.negSucc 138647297, Int.ofNat 86005059, Int.ofNat 52954537,
    Int.negSucc 166524053, Int.ofNat 167871498, Int.negSucc 25985164, Int.negSucc 120700067, Int.ofNat 266806735, Int.negSucc 127536971, Int.negSucc 180061794, Int.ofNat 119314316,
    Int.negSucc 240197769, Int.negSucc 108863459, Int.ofNat 463334940, Int.ofNat 299156228, Int.negSucc 205554600, Int.negSucc 184171055, Int.ofNat 11867811, Int.negSucc 21951288,
    Int.negSucc 43147348, Int.ofNat 52939904, Int.ofNat 83987621, Int.ofNat 16250320, Int.negSucc 45962074, Int.negSucc 48421198, Int.negSucc 9077544, Int.ofNat 21844938,
    Int.ofNat 20886344, Int.ofNat 7644145, Int.negSucc 1797851, Int.negSucc 6417725, Int.negSucc 5175631, Int.negSucc 1793817, Int.negSucc 242656, Int.ofNat 491550,
    Int.ofNat 555663, Int.ofNat 232371, Int.ofNat 121785, Int.ofNat 24769, Int.negSucc 3978, Int.negSucc 1484, Int.negSucc 4686, Int.negSucc 579
],
  [
    Int.ofNat 33304031704063, Int.negSucc 65910888411148, Int.ofNat 63629478814461, Int.negSucc 59332058989711, Int.ofNat 52683998825942, Int.negSucc 43796935464362, Int.ofNat 33394283894270, Int.negSucc 22692500141574,
    Int.ofNat 13049652556215, Int.negSucc 5543144362666, Int.ofNat 667930938332, Int.ofNat 1729383763704, Int.negSucc 2281363993515, Int.ofNat 1803078774876, Int.negSucc 1008115028708, Int.ofNat 343604189876,
    Int.ofNat 28205567504, Int.negSucc 143465907418, Int.ofNat 117591762455, Int.negSucc 55017406103, Int.ofNat 10347599467, Int.ofNat 6021494448, Int.negSucc 5675362949, Int.ofNat 1317905233,
    Int.ofNat 847136864, Int.negSucc 741746208, Int.ofNat 110840005, Int.ofNat 133113262, Int.ofNat 100868802, Int.negSucc 187835857, Int.ofNat 166179797, Int.ofNat 27850846,
    Int.negSucc 159924397, Int.ofNat 147086956, Int.negSucc 134194654, Int.negSucc 7207181, Int.ofNat 60304340, Int.negSucc 122136172, Int.ofNat 93292749, Int.ofNat 7411588,
    Int.negSucc 116984620, Int.ofNat 149684552, Int.negSucc 38335921, Int.negSucc 83130669, Int.ofNat 244539903, Int.negSucc 145851105, Int.negSucc 171497932, Int.ofNat 113281766,
    Int.negSucc 249872191, Int.negSucc 63873063, Int.ofNat 486850272, Int.ofNat 255073266, Int.negSucc 226889119, Int.negSucc 169003849, Int.ofNat 14410270, Int.negSucc 21711330,
    Int.negSucc 37440786, Int.ofNat 53960562, Int.ofNat 84717799, Int.ofNat 12403760, Int.negSucc 52711517, Int.negSucc 45517476, Int.negSucc 3904763, Int.ofNat 20915977,
    Int.ofNat 20418367, Int.ofNat 7835552, Int.negSucc 3312908, Int.negSucc 6443577, Int.negSucc 4579367, Int.negSucc 1967388, Int.negSucc 32219, Int.ofNat 568396,
    Int.ofNat 457257, Int.ofNat 273899, Int.ofNat 93122, Int.ofNat 21312, Int.negSucc 97, Int.negSucc 5646, Int.negSucc 2327, Int.negSucc 1463
],
  [
    Int.negSucc 95943396363390, Int.ofNat 183561000794543, Int.negSucc 160215907166948, Int.ofNat 126321878204025, Int.negSucc 88030781927909, Int.ofNat 51632839242865, Int.negSucc 22081814368739, Int.ofNat 2019917834628,
    Int.ofNat 8446204642041, Int.negSucc 11228400702726, Int.ofNat 9267176068098, Int.negSucc 5468938469196, Int.ofNat 1938117384219, Int.ofNat 309749245999, Int.negSucc 1189192152617, Int.ofNat 1139414808689,
    Int.negSucc 708297672204, Int.ofNat 287416913854, Int.negSucc 38782880897, Int.negSucc 45710471286, Int.ofNat 41429442761, Int.negSucc 15789497788, Int.negSucc 111092995, Int.ofNat 3209277601,
    Int.negSucc 1095633982, Int.negSucc 588353819, Int.ofNat 700648308, Int.negSucc 182077821, Int.ofNat 47726138, Int.negSucc 92225805, Int.ofNat 185538918, Int.negSucc 52647319,
    Int.negSucc 136921713, Int.ofNat 199978721, Int.negSucc 212606152, Int.ofNat 57364379, Int.ofNat 32692376, Int.negSucc 126197774, Int.ofNat 120823918, Int.negSucc 44135368,
    Int.negSucc 68932985, Int.ofNat 131553215, Int.negSucc 47487888, Int.negSucc 42672052, Int.ofNat 212652358, Int.negSucc 159776805, Int.negSucc 161624905, Int.ofNat 99792692,
    Int.negSucc 251549189, Int.negSucc 11302288, Int.ofNat 503816044, Int.ofNat 207071118, Int.negSucc 250188696, Int.negSucc 153207143, Int.ofNat 21844214, Int.negSucc 23921795,
    Int.negSucc 33054951, Int.ofNat 59998880, Int.ofNat 82995235, Int.ofNat 4670219, Int.negSucc 56352446, Int.negSucc 42076037, Int.negSucc 330263, Int.ofNat 21520145,
    Int.ofNat 19972054, Int.ofNat 6790451, Int.negSucc 4252693, Int.negSucc 6368152, Int.negSucc 4305559, Int.negSucc 1855528, Int.ofNat 138088, Int.ofNat 583631,
    Int.ofNat 423481, Int.ofNat 276295, Int.ofNat 72873, Int.ofNat 19882, Int.negSucc 574, Int.negSucc 6805, Int.negSucc 1394, Int.negSucc 1763
]
]

private def st_HH_ccc4_p1 : List (List Int) := [
  [
    Int.negSucc 770835321549, Int.ofNat 3917337323760, Int.negSucc 10230950732178, Int.ofNat 18343813650857, Int.negSucc 25572138162056, Int.ofNat 29634975770743, Int.negSucc 29397215664635, Int.ofNat 25139370501589,
    Int.negSucc 18291026802671, Int.ofNat 10791175207228, Int.negSucc 4369441171499, Int.ofNat 38385358677, Int.ofNat 2048611103444, Int.negSucc 2397677501535, Int.ofNat 1796140065679, Int.negSucc 953714306803,
    Int.ofNat 299375334346, Int.ofNat 37250563261, Int.negSucc 122758114869, Int.ofNat 86797168227, Int.negSucc 31151327158, Int.negSucc 472571903, Int.ofNat 6981578538, Int.negSucc 2957371572,
    Int.negSucc 707176564, Int.ofNat 1154293767, Int.negSucc 52455511, Int.negSucc 595754668, Int.ofNat 574838327, Int.negSucc 194389037, Int.ofNat 32109611, Int.ofNat 27946314,
    Int.negSucc 98989933, Int.ofNat 169308591, Int.negSucc 267328216, Int.ofNat 165019546, Int.negSucc 34823517, Int.negSucc 133517331, Int.ofNat 175848585, Int.negSucc 115076265,
    Int.negSucc 19704321, Int.ofNat 120468889, Int.negSucc 59618083, Int.negSucc 308916, Int.ofNat 174317157, Int.negSucc 169441234, Int.negSucc 151554366, Int.ofNat 79335877,
    Int.negSucc 242156932, Int.ofNat 45803185, Int.ofNat 511500063, Int.ofNat 158053476, Int.negSucc 276749629, Int.negSucc 136311255, Int.ofNat 36528494, Int.negSucc 31801513,
    Int.negSucc 29075043, Int.ofNat 73548846, Int.ofNat 75133713, Int.negSucc 6717258, Int.negSucc 53814488, Int.negSucc 40104742, Int.ofNat 981882, Int.ofNat 25428694,
    Int.ofNat 18615673, Int.ofNat 3979731, Int.negSucc 3680904, Int.negSucc 6546730, Int.negSucc 4545386, Int.negSucc 1117308, Int.ofNat 68713, Int.ofNat 551359,
    Int.ofNat 518232, Int.ofNat 177429, Int.ofNat 94176, Int.ofNat 10964, Int.negSucc 5929, Int.negSucc 2190, Int.negSucc 3932, Int.negSucc 435
],
  [
    Int.ofNat 88706580719712, Int.negSucc 170456534784955, Int.ofNat 150818067912290, Int.negSucc 121907537535749, Int.ofNat 88529592664921, Int.negSucc 55792402181247, Int.ofNat 27992942406773, Int.negSucc 7778138390607,
    Int.negSucc 4191630045526, Int.ofNat 9015354516916, Int.negSucc 8887138483706, Int.ofNat 6264719792037, Int.negSucc 3165344252931, Int.ofNat 791361777474, Int.ofNat 475177849601, Int.negSucc 817692392200,
    Int.ofNat 647294741765, Int.negSucc 337271296035, Int.ofNat 99071098520, Int.ofNat 13075992544, Int.negSucc 34554908171, Int.ofNat 19634957199, Int.negSucc 3868117912, Int.negSucc 2223468008,
    Int.ofNat 1764495877, Int.negSucc 104716873, Int.negSucc 311982614, Int.negSucc 68520842, Int.ofNat 499287970, Int.negSucc 446826366, Int.ofNat 223167902, Int.ofNat 16626620,
    Int.negSucc 186991157, Int.ofNat 244726423, Int.negSucc 308024870, Int.ofNat 216304821, Int.negSucc 88489035, Int.negSucc 106049375, Int.ofNat 199972095, Int.negSucc 194512884,
    Int.ofNat 59227673, Int.ofNat 89391428, Int.negSucc 73450089, Int.ofNat 57952346, Int.ofNat 125485201, Int.negSucc 183119331, Int.negSucc 136164541, Int.ofNat 60100900,
    Int.negSucc 236284239, Int.ofNat 114414770, Int.ofNat 519487213, Int.ofNat 85730193, Int.negSucc 296159366, Int.negSucc 106048432, Int.ofNat 38965897, Int.negSucc 35333887,
    Int.negSucc 17915291, Int.ofNat 76482983, Int.ofNat 70077969, Int.negSucc 13242135, Int.negSucc 58935254, Int.negSucc 35700548, Int.ofNat 7418436, Int.ofNat 24761523,
    Int.ofNat 16998289, Int.ofNat 3602865, Int.negSucc 5039939, Int.negSucc 6570077, Int.negSucc 3831757, Int.negSucc 1138518, Int.ofNat 254711, Int.ofNat 614640,
    Int.ofNat 426390, Int.ofNat 198582, Int.ofNat 66623, Int.ofNat 9135, Int.negSucc 5205, Int.negSucc 3735, Int.negSucc 2847, Int.negSucc 686
],
  [
    Int.negSucc 30043065442407, Int.ofNat 54733038735544, Int.negSucc 40114142001041, Int.ofNat 20074310238855, Int.ofNat 389275081115, Int.negSucc 16689081323272, Int.ofNat 25956055818445, Int.negSucc 27652939726045,
    Int.ofNat 23346229070130, Int.negSucc 15822381425135, Int.ofNat 7966613323232, Int.negSucc 1853746494741, Int.negSucc 1658310724194, Int.ofNat 2800557516347, Int.negSucc 2422343508574, Int.ofNat 1460807974622,
    Int.negSucc 578971795615, Int.ofNat 55132567487, Int.ofNat 127743196714, Int.negSucc 116605108790, Int.ofNat 51165829004, Int.negSucc 5104315875, Int.negSucc 8813247554, Int.ofNat 5406661287,
    Int.ofNat 12495520, Int.negSucc 1671513094, Int.ofNat 904053981, Int.negSucc 28020577, Int.ofNat 60526023, Int.negSucc 350066663, Int.ofNat 417101413, Int.negSucc 154596528,
    Int.negSucc 202657838, Int.ofNat 364944963, Int.negSucc 405101369, Int.ofNat 275866803, Int.negSucc 118522655, Int.negSucc 92092392, Int.ofNat 215529202, Int.negSucc 264735839,
    Int.ofNat 142419127, Int.ofNat 46474342, Int.negSucc 80070825, Int.ofNat 122991226, Int.ofNat 61520733, Int.negSucc 192008738, Int.negSucc 112951171, Int.ofNat 30886868,
    Int.negSucc 221293463, Int.ofNat 194047311, Int.ofNat 508689447, Int.ofNat 4982290, Int.negSucc 304512759, Int.negSucc 75170165, Int.ofNat 40486094, Int.negSucc 36724981,
    Int.negSucc 8574528, Int.ofNat 80458585, Int.ofNat 64986613, Int.negSucc 23404764, Int.negSucc 62544838, Int.negSucc 28598311, Int.ofNat 12497303, Int.ofNat 23718817,
    Int.ofNat 15968839, Int.ofNat 2505799, Int.negSucc 6400061, Int.negSucc 6205784, Int.negSucc 3275108, Int.negSucc 1110985, Int.ofNat 480764, Int.ofNat 630455,
    Int.ofNat 344417, Int.ofNat 216846, Int.ofNat 38589, Int.ofNat 5861, Int.negSucc 1761, Int.negSucc 7343, Int.negSucc 446, Int.negSucc 1559
],
  [
    Int.negSucc 69107160656994, Int.ofNat 134243159383978, Int.negSucc 122749553269437, Int.ofNat 104988189538880, Int.negSucc 82990215638959, Int.ofNat 59363847774747, Int.negSucc 36900192195624, Int.ofNat 18039153483694,
    Int.negSucc 4355599765933, Int.negSucc 3738053381580, Int.ofNat 6949030299080, Int.negSucc 6738776522924, Int.ofNat 4788636516821, Int.negSucc 2508474101361, Int.ofNat 752967994445, Int.ofNat 201280683863,
    Int.negSucc 484704995754, Int.ofNat 393692207209, Int.negSucc 197876635120, Int.ofNat 48788070402, Int.ofNat 16017387392, Int.negSucc 22760577192, Int.ofNat 9490243342, Int.ofNat 779040289,
    Int.negSucc 2965328743, Int.ofNat 1090084680, Int.ofNat 740547400, Int.negSucc 1032468846, Int.ofNat 626444120, Int.negSucc 252405198, Int.ofNat 160467974, Int.negSucc 119984192,
    Int.negSucc 95266075, Int.ofNat 326335294, Int.negSucc 490130727, Int.ofNat 418154176, Int.negSucc 199317189, Int.negSucc 97659287, Int.ofNat 270910734, Int.negSucc 348281266,
    Int.ofNat 215255325, Int.ofNat 12792988, Int.negSucc 82558487, Int.ofNat 181822432, Int.negSucc 11892523, Int.negSucc 185468343, Int.negSucc 92847961, Int.negSucc 7513542,
    Int.negSucc 183904603, Int.ofNat 268296154, Int.ofNat 476293606, Int.negSucc 70005466, Int.negSucc 310422559, Int.negSucc 43244166, Int.ofNat 48303228, Int.negSucc 45222795,
    Int.ofNat 1618999, Int.ofNat 91841789, Int.ofNat 51073033, Int.negSucc 36331550, Int.negSucc 57727259, Int.negSucc 23582226, Int.ofNat 14630669, Int.ofNat 26225995,
    Int.ofNat 13710540, Int.negSucc 420986, Int.negSucc 5928165, Int.negSucc 6107896, Int.negSucc 3276497, Int.negSucc 431949, Int.ofNat 446246, Int.ofNat 577452,
    Int.ofNat 402899, Int.ofNat 133046, Int.ofNat 48712, Int.ofNat 1040, Int.negSucc 6880, Int.negSucc 3121, Int.negSucc 2398, Int.negSucc 503
],
  [
    Int.ofNat 50662222638033, Int.negSucc 94932799553772, Int.ofNat 77227206441839, Int.negSucc 52191774283155, Int.ofNat 25189206116694, Int.negSucc 1473634393220, Int.negSucc 15172233704709, Int.ofNat 23250794843505,
    Int.negSucc 23590364571343, Int.ofNat 18675608516557, Int.negSucc 11582995477374, Int.ofNat 4948825130888, Int.negSucc 326196574064, Int.negSucc 1926484673860, Int.ofNat 2318843852710, Int.negSucc 1713434914943,
    Int.ofNat 876884801222, Int.negSucc 251328176852, Int.negSucc 49727979346, Int.ofNat 110894378012, Int.negSucc 68286009507, Int.ofNat 17785241124, Int.ofNat 5762941619, Int.negSucc 7184997291,
    Int.ofNat 1860148547, Int.ofNat 1209330322, Int.negSucc 842302487, Int.negSucc 401944096, Int.ofNat 971742382, Int.negSucc 722268187, Int.ofNat 266169369, Int.negSucc 4217964,
    Int.negSucc 195044940, Int.ofNat 345343629, Int.negSucc 490949428, Int.ofNat 484858757, Int.negSucc 284661581, Int.negSucc 53476623, Int.ofNat 295204531, Int.negSucc 439592340,
    Int.ofNat 310303640, Int.negSucc 32988659, Int.negSucc 87427838, Int.ofNat 247265633, Int.negSucc 90741844, Int.negSucc 178076695, Int.negSucc 68318605, Int.negSucc 44157982,
    Int.negSucc 142494919, Int.ofNat 343768409, Int.ofNat 429217003, Int.negSucc 157496607, Int.negSucc 300367061, Int.negSucc 3374310, Int.ofNat 44631729, Int.negSucc 49351991,
    Int.ofNat 17170598, Int.ofNat 94703458, Int.ofNat 37338283, Int.negSucc 45500024, Int.negSucc 55926841, Int.negSucc 16951057, Int.ofNat 19280590, Int.ofNat 25833085,
    Int.ofNat 11040905, Int.negSucc 1975991, Int.negSucc 6288192, Int.negSucc 5908795, Int.negSucc 2780885, Int.negSucc 110476, Int.ofNat 492376, Int.ofNat 571872,
    Int.ofNat 376196, Int.ofNat 96512, Int.ofNat 43784, Int.negSucc 3044, Int.negSucc 8440, Int.negSucc 1374, Int.negSucc 3084, Int.ofNat 72
],
  [
    Int.ofNat 41051453803278, Int.negSucc 81369484255068, Int.ofNat 78858641705828, Int.negSucc 73841177375452, Int.ofNat 65671103546224, Int.negSucc 54322538830122, Int.ofNat 40677130725501, Int.negSucc 26401836836503,
    Int.ofNat 13461563666791, Int.negSucc 3488617211338, Int.negSucc 2709964993262, Int.ofNat 5305579200245, Int.negSucc 5234328625908, Int.ofNat 3752422913389, Int.negSucc 1980690825201, Int.ofNat 616869574541,
    Int.ofNat 112979488913, Int.negSucc 319753525000, Int.ofNat 246626880603, Int.negSucc 106755630692, Int.ofNat 11174620793, Int.ofNat 20997102386, Int.negSucc 16037247480, Int.ofNat 3487230453,
    Int.ofNat 2826353839, Int.negSucc 2585717771, Int.ofNat 641125752, Int.ofNat 234143866, Int.ofNat 142164645, Int.negSucc 650103438, Int.ofNat 604523253, Int.negSucc 226684070,
    Int.negSucc 242844852, Int.ofNat 493658971, Int.negSucc 565105875, Int.ofNat 513100894, Int.negSucc 307291783, Int.negSucc 17391805, Int.ofNat 282212661, Int.negSucc 500676970,
    Int.ofNat 408006762, Int.negSucc 99671163, Int.negSucc 79213421, Int.ofNat 314719427, Int.negSucc 183257792, Int.negSucc 160351305, Int.negSucc 37570901, Int.negSucc 85545613,
    Int.negSucc 90267082, Int.ofNat 415668775, Int.ofNat 358398320, Int.negSucc 248177912, Int.negSucc 270453951, Int.ofNat 38574888, Int.ofNat 31021932, Int.negSucc 47668132,
    Int.ofNat 35325508, Int.ofNat 89691359, Int.ofNat 24871374, Int.negSucc 52055181, Int.negSucc 56618165, Int.negSucc 7727785, Int.ofNat 25494672, Int.ofNat 22060801,
    Int.ofNat 8589331, Int.negSucc 2157211, Int.negSucc 7743903, Int.negSucc 5398407, Int.negSucc 1750420, Int.negSucc 308164, Int.ofNat 705668, Int.ofNat 615437,
    Int.ofNat 219713, Int.ofNat 147350, Int.ofNat 6587, Int.negSucc 4570, Int.negSucc 2242, Int.negSucc 6370, Int.ofNat 129, Int.negSucc 1107
],
  [
    Int.negSucc 56360226190717, Int.ofNat 106920550706986, Int.negSucc 90682873482458, Int.ofNat 67205150716299, Int.negSucc 40928241842361, Int.ofNat 16445118529837, Int.ofNat 2589624164388, Int.negSucc 14236937850524,
    Int.ofNat 18512903011773, Int.negSucc 17048154599340, Int.ofNat 12327683304463, Int.negSucc 6816468209456, Int.ofNat 2283266710913, Int.ofNat 480793710698, Int.negSucc 1545580020835, Int.ofNat 1475330501887,
    Int.negSucc 928002341147, Int.ofNat 381174097766, Int.negSucc 46523664468, Int.negSucc 72880234209, Int.ofNat 67489005500, Int.negSucc 27180007120, Int.negSucc 489084184, Int.ofNat 7607660740,
    Int.negSucc 3918062168, Int.negSucc 322572467, Int.ofNat 1728152522, Int.negSucc 1132024863, Int.ofNat 420908329, Int.negSucc 287663822, Int.ofNat 320171248, Int.negSucc 268327911,
    Int.negSucc 88579291, Int.ofNat 451402720, Int.negSucc 630200041, Int.ofNat 617789736, Int.negSucc 360795638, Int.negSucc 13094024, Int.ofNat 298284994, Int.negSucc 546058103,
    Int.ofNat 471591065, Int.negSucc 151262748, Int.negSucc 58985587, Int.ofNat 358546015, Int.negSucc 274911981, Int.negSucc 123163778, Int.negSucc 10412265, Int.negSucc 131686277,
    Int.negSucc 15061662, Int.ofNat 468335498, Int.ofNat 253371676, Int.negSucc 317289126, Int.negSucc 224869026, Int.ofNat 69080627, Int.ofNat 22213906, Int.negSucc 46257137,
    Int.ofNat 48355366, Int.ofNat 91019756, Int.ofNat 7039001, Int.negSucc 63580746, Int.negSucc 47223138, Int.ofNat 1477395, Int.ofNat 25585722, Int.ofNat 21569956,
    Int.ofNat 6492512, Int.negSucc 5030140, Int.negSucc 7247827, Int.negSucc 4610812, Int.negSucc 1729614, Int.ofNat 226094, Int.ofNat 719207, Int.ofNat 490519,
    Int.ofNat 261122, Int.ofNat 81266, Int.ofNat 9198, Int.negSucc 5228, Int.negSucc 5491, Int.negSucc 3669, Int.negSucc 672, Int.negSucc 635
],
  [
    Int.negSucc 14581356106082, Int.ofNat 30951374618218, Int.negSucc 35506937737030, Int.ofNat 40726156062321, Int.negSucc 44058740143090, Int.ofNat 43514118330985, Int.negSucc 38413985483617, Int.ofNat 29595266075370,
    Int.negSucc 19017397034369, Int.ofNat 8980358464815, Int.negSucc 1310590511852, Int.negSucc 3157547350990, Int.ofNat 4642107060098, Int.negSucc 4080362414911, Int.ofNat 2617354081495, Int.negSucc 1168241064170,
    Int.ofNat 205878354795, Int.ofNat 208146363193, Int.negSucc 250002464809, Int.ofNat 142340605511, Int.negSucc 36633496682, Int.negSucc 13241671494, Int.ofNat 18006321437, Int.negSucc 6531742176,
    Int.negSucc 1681986299, Int.ofNat 2836031922, Int.negSucc 556199077, Int.negSucc 1117006427, Int.ofNat 1217539815, Int.negSucc 673121611, Int.ofNat 170514014, Int.negSucc 53151308,
    Int.negSucc 110900285, Int.ofNat 365830575, Int.negSucc 572633882, Int.ofNat 662550850, Int.negSucc 431632711, Int.ofNat 26668030, Int.ofNat 300744656, Int.negSucc 586832102,
    Int.ofNat 527744226, Int.negSucc 195237392, Int.negSucc 40686389, Int.ofNat 386417117, Int.negSucc 355563973, Int.negSucc 75077362, Int.ofNat 10710872, Int.negSucc 168582671,
    Int.ofNat 71430036, Int.ofNat 489211594, Int.ofNat 132286667, Int.negSucc 367753539, Int.negSucc 169059517, Int.ofNat 98657734, Int.ofNat 7976575, Int.negSucc 44921743,
    Int.ofNat 67284107, Int.ofNat 86026144, Int.negSucc 16463702, Int.negSucc 67631780, Int.negSucc 35757179, Int.ofNat 7251931, Int.ofNat 27135145, Int.ofNat 20825901,
    Int.ofNat 2438897, Int.negSucc 6680068, Int.negSucc 6290986, Int.negSucc 4401979, Int.negSucc 1317656, Int.ofNat 710524, Int.ofNat 574410, Int.ofNat 459769,
    Int.ofNat 264870, Int.ofNat 15801, Int.ofNat 21522, Int.negSucc 9244, Int.negSucc 8524, Int.ofNat 389, Int.negSucc 2642, Int.ofNat 472
]
]

private def st_HH_ccc4_p2 : List (List Int) := [
  [
    Int.ofNat 50305704100705, Int.negSucc 96492467329643, Int.ofNat 84775854707025, Int.negSucc 67282971752484, Int.ofNat 46714179103919, Int.negSucc 26156083297694, Int.ofNat 8463672155149, Int.ofNat 4338701478209,
    Int.negSucc 11456759584402, Int.ofNat 13380302141742, Int.negSucc 11570323639038, Int.ofNat 7896936204900, Int.negSucc 4048404366333, Int.ofNat 1118922702640, Int.ofNat 508345687403, Int.negSucc 1012906125308,
    Int.ofNat 846725908974, Int.negSucc 459276754998, Int.ofNat 135875558736, Int.ofNat 27404196839, Int.negSucc 60735095090, Int.ofNat 35574373486, Int.negSucc 6306607775, Int.negSucc 6283110424,
    Int.ofNat 5667242634, Int.negSucc 1277795774, Int.negSucc 877251205, Int.ofNat 513400295, Int.ofNat 484673645, Int.negSucc 937013847, Int.ofNat 565051756, Int.negSucc 125200374,
    Int.negSucc 241357939, Int.ofNat 445200688, Int.negSucc 506844120, Int.ofNat 584513129, Int.negSucc 423206586, Int.ofNat 89320999, Int.ofNat 234976254, Int.negSucc 576998663,
    Int.ofNat 572884016, Int.negSucc 250603562, Int.negSucc 13150960, Int.ofNat 398301887, Int.negSucc 421670124, Int.negSucc 25755711, Int.ofNat 33998005, Int.negSucc 189760741,
    Int.ofNat 149687492, Int.ofNat 486110579, Int.negSucc 193772, Int.negSucc 407801571, Int.negSucc 88783258, Int.ofNat 121201654, Int.negSucc 22035585, Int.negSucc 28029979,
    Int.ofNat 85660972, Int.ofNat 64649045, Int.negSucc 31331461, Int.negSucc 65810712, Int.negSucc 31262203, Int.ofNat 17124952, Int.ofNat 30582471, Int.ofNat 14230745,
    Int.negSucc 53083, Int.negSucc 6107514, Int.negSucc 7323608, Int.negSucc 3505316, Int.negSucc 302559, Int.ofNat 393238, Int.ofNat 735221, Int.ofNat 457581,
    Int.ofNat 115982, Int.ofNat 65809, Int.negSucc 9484, Int.negSucc 8421, Int.negSucc 2877, Int.negSucc 3509, Int.negSucc 102, Int.negSucc 426
],
  [
    Int.negSucc 4898034959416, Int.ofNat 6639789674425, Int.ofNat 1858318522383, Int.negSucc 13113247645788, Int.ofNat 23788647875688, Int.negSucc 30888611614087, Int.ofNat 32685317090474, Int.negSucc 29159391360792,
    Int.ofNat 21818177948459, Int.negSucc 13009586390782, Int.ofNat 5035805627365, Int.ofNat 569427374499, Int.negSucc 3353053890967, Int.ofNat 3797248412676, Int.negSucc 2877153031693, Int.ofNat 1567443195376,
    Int.negSucc 513409472992, Int.negSucc 54965935954, Int.ofNat 212507214824, Int.negSucc 155626386474, Int.ofNat 54890162404, Int.ofNat 6493588715, Int.negSucc 19968552314, Int.ofNat 10279605875,
    Int.ofNat 369658172, Int.negSucc 3648759586, Int.ofNat 2130660414, Int.negSucc 188947404, Int.negSucc 330491147, Int.negSucc 214888352, Int.ofNat 484529394, Int.negSucc 365784624,
    Int.negSucc 76064752, Int.ofNat 446096028, Int.negSucc 520177161, Int.ofNat 546040100, Int.negSucc 362924530, Int.ofNat 82897354, Int.ofNat 177146367, Int.negSucc 503907288,
    Int.ofNat 551855877, Int.negSucc 283832420, Int.ofNat 29298204, Int.ofNat 370661707, Int.negSucc 467712954, Int.ofNat 40749025, Int.ofNat 52115911, Int.negSucc 206550186,
    Int.ofNat 238677049, Int.ofNat 439485517, Int.negSucc 152555086, Int.negSucc 397507809, Int.negSucc 2404684, Int.ofNat 118382692, Int.negSucc 40451555, Int.negSucc 9491661,
    Int.ofNat 93885248, Int.ofNat 48738461, Int.negSucc 49076012, Int.negSucc 66154902, Int.negSucc 17145832, Int.ofNat 24940746, Int.ofNat 27808541, Int.ofNat 10935876,
    Int.negSucc 2177147, Int.negSucc 7482187, Int.negSucc 6588940, Int.negSucc 2556225, Int.negSucc 48279, Int.ofNat 583681, Int.ofNat 720424, Int.ofNat 364632,
    Int.ofNat 88038, Int.ofNat 49105, Int.negSucc 15946, Int.negSucc 8105, Int.negSucc 1077, Int.negSucc 4412, Int.ofNat 990, Int.negSucc 835
],
  [
    Int.negSucc 38226627540027, Int.ofNat 74377608676354, Int.negSucc 68249620006932, Int.ofNat 58439566346728, Int.negSucc 45747882312929, Int.ofNat 31496088666925, Int.negSucc 17415253455011, Int.ofNat 5300225118881,
    Int.ofNat 3455385386323, Int.negSucc 8247949101578, Int.ofNat 9393424163778, Int.negSucc 7940744603233, Int.ofNat 5253119108434, Int.negSucc 2549050432373, Int.ofNat 584735280775, Int.ofNat 422229397006,
    Int.negSucc 658904924134, Int.ofNat 481977245219, Int.negSucc 210787038162, Int.ofNat 22237278079, Int.ofNat 47530022556, Int.negSucc 40718525159, Int.ofNat 12754426277, Int.ofNat 4972924205,
    Int.negSucc 7255410139, Int.ofNat 2582472260, Int.ofNat 1292934841, Int.negSucc 1970698650, Int.ofNat 832457643, Int.negSucc 19840457, Int.negSucc 171897244, Int.negSucc 78420844,
    Int.ofNat 94073168, Int.ofNat 177224851, Int.negSucc 374521827, Int.ofNat 520996123, Int.negSucc 364183325, Int.ofNat 86979911, Int.ofNat 145383957, Int.negSucc 417419368,
    Int.ofNat 477662665, Int.negSucc 272248275, Int.ofNat 63932208, Int.ofNat 295486199, Int.negSucc 461990952, Int.ofNat 108535006, Int.ofNat 51549229, Int.negSucc 192046130,
    Int.ofNat 314753852, Int.ofNat 337934017, Int.negSucc 288517176, Int.negSucc 345603998, Int.ofNat 76323013, Int.ofNat 102684208, Int.negSucc 54880338, Int.ofNat 10543529,
    Int.ofNat 99838349, Int.ofNat 28325369, Int.negSucc 67823170, Int.negSucc 59781823, Int.negSucc 289980, Int.ofNat 28493430, Int.ofNat 23694199, Int.ofNat 8854708,
    Int.negSucc 4939437, Int.negSucc 8836078, Int.negSucc 4862926, Int.negSucc 1886591, Int.negSucc 87152, Int.ofNat 1050895, Int.ofNat 540692, Int.ofNat 231626,
    Int.ofNat 157565, Int.negSucc 30939, Int.ofNat 3013, Int.negSucc 5888, Int.negSucc 7825, Int.ofNat 1794, Int.negSucc 1956, Int.ofNat 528
],
  [
    Int.ofNat 17941510884182, Int.negSucc 32242861074052, Int.ofNat 22255910194276, Int.negSucc 8445399028287, Int.negSucc 5823828091088, Int.ofNat 17324355589711, Int.negSucc 23863695621445, Int.ofNat 24806561337151,
    Int.negSucc 21067187738852, Int.ofNat 14607141056922, Int.negSucc 7664542771830, Int.ofNat 2020175622723, Int.ofNat 1434439729242, Int.negSucc 2726276263285, Int.ofNat 2500889856438, Int.negSucc 1593640295084,
    Int.ofNat 673203369152, Int.negSucc 78408305621, Int.negSucc 153713496326, Int.ofNat 152086549031, Int.negSucc 70022559868, Int.ofNat 4165373976, Int.ofNat 18987278148, Int.negSucc 13662041395,
    Int.ofNat 2379334611, Int.ofNat 3217359794, Int.negSucc 2658248537, Int.ofNat 179671725, Int.ofNat 1018897168, Int.negSucc 869577474, Int.ofNat 126976169, Int.ofNat 184038872,
    Int.negSucc 160728326, Int.ofNat 123922955, Int.negSucc 106553073, Int.ofNat 276282548, Int.negSucc 278531034, Int.ofNat 144830473, Int.ofNat 36195785, Int.negSucc 285444935,
    Int.ofNat 387217304, Int.negSucc 251121710, Int.ofNat 82395018, Int.ofNat 204175564, Int.negSucc 410964521, Int.ofNat 154368525, Int.ofNat 54636878, Int.negSucc 149287025,
    Int.ofNat 351651292, Int.ofNat 202400745, Int.negSucc 393547001, Int.negSucc 265356722, Int.ofNat 149056793, Int.ofNat 73904625, Int.negSucc 70245874, Int.ofNat 40099287,
    Int.ofNat 100413747, Int.negSucc 4424434, Int.negSucc 77385801, Int.negSucc 44270650, Int.ofNat 9637259, Int.ofNat 30882742, Int.ofNat 22405787, Int.ofNat 3161849,
    Int.negSucc 7578210, Int.negSucc 7370763, Int.negSucc 4487974, Int.negSucc 1437508, Int.ofNat 734385, Int.ofNat 808596, Int.ofNat 461617, Int.ofNat 273607,
    Int.ofNat 38044, Int.negSucc 2903, Int.negSucc 4293, Int.negSucc 9971, Int.negSucc 1940, Int.negSucc 763, Int.negSucc 636, Int.ofNat 176
],
  [
    Int.ofNat 22260050118274, Int.negSucc 44562550497092, Int.ofNat 44294904803930, Int.negSucc 42747620359075, Int.ofNat 38913300037843, Int.negSucc 32341082478412, Int.ofNat 23491163734611, Int.negSucc 13676435660921,
    Int.ofNat 4615232222554, Int.ofNat 2189003110216, Int.negSucc 5958594870030, Int.ofNat 6824464577174, Int.negSucc 5639657260933, Int.ofNat 3550921690480, Int.negSucc 1551960112595, Int.ofNat 205726807056,
    Int.ofNat 389003185854, Int.negSucc 443148626814, Int.ofNat 259797163409, Int.negSucc 69297586771, Int.negSucc 29889279127, Int.ofNat 43991583017, Int.negSucc 20261366719, Int.negSucc 1709470707,
    Int.ofNat 8522116156, Int.negSucc 4906192533, Int.negSucc 80569311, Int.ofNat 1835549636, Int.negSucc 1077968801, Int.negSucc 200318580, Int.ofNat 519521332, Int.negSucc 243228218,
    Int.negSucc 78632527, Int.ofNat 187703989, Int.negSucc 44505753, Int.ofNat 51199474, Int.negSucc 76672765, Int.ofNat 111664937, Int.negSucc 80056882, Int.negSucc 73166219,
    Int.ofNat 224220043, Int.negSucc 207710619, Int.ofNat 110130519, Int.ofNat 75818391, Int.negSucc 316366399, Int.ofNat 191205069, Int.ofNat 51541917, Int.negSucc 85480934,
    Int.ofNat 352089097, Int.ofNat 36476248, Int.negSucc 458032488, Int.negSucc 150427234, Int.ofNat 202145239, Int.ofNat 26858160, Int.negSucc 73016211, Int.ofNat 74292286,
    Int.ofNat 86092018, Int.negSucc 37920587, Int.negSucc 76103718, Int.negSucc 28788992, Int.ofNat 17686428, Int.ofNat 34224252, Int.ofNat 17916017, Int.negSucc 3333680,
    Int.negSucc 7588069, Int.negSucc 6322073, Int.negSucc 4554626, Int.negSucc 216409, Int.ofNat 1095009, Int.ofNat 433977, Int.ofNat 587111, Int.ofNat 181199,
    Int.negSucc 41021, Int.ofNat 43355, Int.negSucc 30648, Int.negSucc 3174, Int.ofNat 1142, Int.negSucc 3855, Int.ofNat 1625, Int.negSucc 821
],
  [
    Int.negSucc 20698822442682, Int.ofNat 38738038423111, Int.negSucc 31257802928845, Int.ofNat 20363693918731, Int.negSucc 8104955841334, Int.negSucc 3257212782634, Int.ofNat 11772255343669, Int.negSucc 16279162812063,
    Int.ofNat 16671815482997, Int.negSucc 13839746171791, Int.ofNat 9293014835664, Int.negSucc 4621093177392, Int.ofNat 1001183987274, Int.ofNat 1060099153374, Int.negSucc 1692282114469, Int.ofNat 1408032157000,
    Int.negSucc 787367855060, Int.ofNat 245176983436, Int.ofNat 49412857833, Int.negSucc 120638358211, Int.ofNat 76996607627, Int.negSucc 16286614273, Int.negSucc 14990158081, Int.ofNat 16296383157,
    Int.negSucc 5584404131, Int.negSucc 2389749720, Int.ofNat 3621577010, Int.negSucc 1342435925, Int.negSucc 759516725, Int.ofNat 1066239634, Int.negSucc 442594505, Int.negSucc 159528710,
    Int.ofNat 318804986, Int.negSucc 159305455, Int.ofNat 94354775, Int.negSucc 44072197, Int.ofNat 37185606, Int.ofNat 38601880, Int.negSucc 113959620, Int.ofNat 130172071,
    Int.negSucc 3014682, Int.negSucc 97091494, Int.ofNat 109866318, Int.negSucc 82199728, Int.negSucc 163516160, Int.ofNat 204050689, Int.ofNat 42126385, Int.negSucc 5372912,
    Int.ofNat 313626574, Int.negSucc 149195850, Int.negSucc 469649489, Int.ofNat 1333206, Int.ofNat 213502340, Int.negSucc 35286990, Int.negSucc 45619668, Int.ofNat 95861710,
    Int.ofNat 56032512, Int.negSucc 55657977, Int.negSucc 75346927, Int.negSucc 15922359, Int.ofNat 34423355, Int.ofNat 30616223, Int.ofNat 7656517, Int.negSucc 2953530,
    Int.negSucc 8230298, Int.negSucc 7719548, Int.negSucc 1817807, Int.ofNat 286600, Int.ofNat 488559, Int.ofNat 987859, Int.ofNat 299012, Int.ofNat 46692,
    Int.ofNat 74286, Int.negSucc 46418, Int.ofNat 1079, Int.negSucc 4634, Int.negSucc 3409, Int.ofNat 828, Int.negSucc 661, Int.ofNat 153
],
  [
    Int.negSucc 9388338604169, Int.ofNat 19882019243651, Int.negSucc 22686871972418, Int.ofNat 25856434520366, Int.negSucc 27754106195503, Int.ofNat 27081660639554, Int.negSucc 23387025260130, Int.ofNat 17234974954025,
    Int.negSucc 9978426057981, Int.ofNat 3235137588700, Int.ofNat 1697425110244, Int.negSucc 4243099824022, Int.ofNat 4617111439239, Int.negSucc 3583347913012, Int.ofNat 2055056880598, Int.negSucc 738619402936,
    Int.negSucc 38774055463, Int.ofNat 296874014039, Int.negSucc 241923962353, Int.ofNat 95316490943, Int.ofNat 9563523135, Int.negSucc 40556532451, Int.ofNat 25768722081, Int.negSucc 3000879517,
    Int.negSucc 7852941739, Int.ofNat 6590535155, Int.negSucc 1501804376, Int.negSucc 1467366562, Int.ofNat 1240449844, Int.ofNat 56374886, Int.negSucc 743669103, Int.ofNat 508307468,
    Int.ofNat 90883327, Int.negSucc 420918728, Int.ofNat 459813084, Int.negSucc 302530806, Int.ofNat 126966501, Int.ofNat 60167269, Int.negSucc 175676763, Int.ofNat 295235684,
    Int.negSucc 201316470, Int.ofNat 24284778, Int.ofNat 71699443, Int.negSucc 223557351, Int.ofNat 30856732, Int.ofNat 174130882, Int.ofNat 29576939, Int.ofNat 99744243,
    Int.ofNat 209504506, Int.negSucc 325805561, Int.negSucc 388774730, Int.ofNat 134472419, Int.ofNat 179744628, Int.negSucc 74943197, Int.negSucc 17519772, Int.ofNat 108841687,
    Int.ofNat 29313826, Int.negSucc 82912847, Int.negSucc 64470436, Int.ofNat 9995635, Int.ofNat 36614631, Int.ofNat 23194645, Int.ofNat 5604175, Int.negSucc 6829109,
    Int.negSucc 9647721, Int.negSucc 4941629, Int.negSucc 1232100, Int.ofNat 329662, Int.ofNat 1028691, Int.ofNat 669573, Int.ofNat 202218, Int.ofNat 70186,
    Int.ofNat 11729, Int.negSucc 27833, Int.negSucc 3868, Int.negSucc 712, Int.negSucc 5249, Int.ofNat 2828, Int.negSucc 1746, Int.ofNat 724
],
  [
    Int.ofNat 20075566204848, Int.negSucc 38268274314300, Int.ofNat 32898101454595, Int.negSucc 24846170843833, Int.ofNat 15343643421194, Int.negSucc 5855494417265, Int.negSucc 2197945835718, Int.ofNat 7751828065096,
    Int.negSucc 10344821739748, Int.ofNat 10205785974147, Int.negSucc 8131975908708, Int.ofNat 5196772180397, Int.negSucc 2398475679689, Int.ofNat 387188425504, Int.ofNat 638478223730, Int.negSucc 852486009610,
    Int.ofNat 612636536987, Int.negSucc 262812316314, Int.ofNat 12509981765, Int.ofNat 83691403095, Int.negSucc 71607592335, Int.ofNat 24223386626, Int.ofNat 9346051303, Int.negSucc 16705134177,
    Int.ofNat 8486948587, Int.ofNat 742882677, Int.negSucc 4265981091, Int.ofNat 2895386024, Int.negSucc 535318643, Int.negSucc 510871517, Int.ofNat 294534852, Int.ofNat 194822228,
    Int.negSucc 167135764, Int.negSucc 220725818, Int.ofNat 564375313, Int.negSucc 618786303, Int.ofNat 364269060, Int.ofNat 29069201, Int.negSucc 271659942, Int.ofNat 484023103,
    Int.negSucc 389574375, Int.ofNat 129515275, Int.ofNat 23562509, Int.negSucc 324540377, Int.ofNat 223147251, Int.ofNat 101404417, Int.ofNat 43603927, Int.ofNat 184735049,
    Int.ofNat 52562336, Int.negSucc 433535773, Int.negSucc 257768863, Int.ofNat 234897085, Int.ofNat 125453445, Int.negSucc 111140414, Int.ofNat 23078374, Int.ofNat 117323166,
    Int.negSucc 16840047, Int.negSucc 98003355, Int.negSucc 36402074, Int.ofNat 25060793, Int.ofNat 33706505, Int.ofNat 20452531, Int.ofNat 85255, Int.negSucc 11018388,
    Int.negSucc 7558196, Int.negSucc 3207421, Int.negSucc 1256324, Int.ofNat 1019590, Int.ofNat 1192698, Int.ofNat 252577, Int.ofNat 229635, Int.ofNat 83117,
    Int.negSucc 79636, Int.ofNat 20698, Int.negSucc 11761, Int.negSucc 8381, Int.ofNat 5960, Int.negSucc 4263, Int.ofNat 1868, Int.negSucc 723
]
]

private def st_HH_ccc4_p3 : List (List Int) := [
  [
    Int.negSucc 2545995116158, Int.ofNat 3002025642396, Int.ofNat 2581517276261, Int.negSucc 9843968791268, Int.ofNat 16482399749225, Int.negSucc 20498250361448, Int.ofNat 20844608526631, Int.negSucc 17693430894439,
    Int.ofNat 12247166349343, Int.negSucc 6203358572981, Int.ofNat 1115093815688, Int.ofNat 2093762142202, Int.negSucc 3291581920446, Int.ofNat 2977601974230, Int.negSucc 1926412568927, Int.ofNat 831546289103,
    Int.negSucc 90706050947, Int.negSucc 217525901624, Int.ofNat 222209666712, Int.negSucc 107776864221, Int.ofNat 6817569383, Int.ofNat 33407077729, Int.negSucc 26910015728, Int.ofNat 6288297059,
    Int.ofNat 6282072022, Int.negSucc 7043248324, Int.ofNat 2086031554, Int.ofNat 1830652018, Int.negSucc 2525242310, Int.ofNat 1339143012, Int.negSucc 58044420, Int.negSucc 350951914,
    Int.ofNat 324437388, Int.negSucc 319216630, Int.ofNat 433953296, Int.negSucc 602388965, Int.ofNat 493230298, Int.negSucc 104157543, Int.negSucc 233907002, Int.ofNat 601790582,
    Int.negSucc 573738974, Int.ofNat 247473101, Int.negSucc 27000163, Int.negSucc 395786067, Int.ofNat 389869846, Int.ofNat 26953349, Int.ofNat 47817984, Int.ofNat 235230053,
    Int.negSucc 105228937, Int.negSucc 485523714, Int.negSucc 81793921, Int.ofNat 304086162, Int.ofNat 27071236, Int.negSucc 119462439, Int.ofNat 80756032, Int.ofNat 92145989,
    Int.negSucc 61269679, Int.negSucc 89162057, Int.negSucc 14121406, Int.ofNat 35197356, Int.ofNat 34849276, Int.ofNat 11752115, Int.negSucc 6966713, Int.negSucc 9775319,
    Int.negSucc 6116398, Int.negSucc 3048573, Int.ofNat 76251, Int.ofNat 1435913, Int.ofNat 652764, Int.ofNat 308155, Int.ofNat 223512, Int.negSucc 69693,
    Int.negSucc 5734, Int.ofNat 5514, Int.negSucc 22681, Int.ofNat 8672, Int.negSucc 4340, Int.ofNat 810, Int.ofNat 22, Int.negSucc 160
],
  [
    Int.negSucc 12310066979481, Int.ofNat 24458736535418, Int.negSucc 23733766352676, Int.ofNat 21882907645934, Int.negSucc 18410780192981, Int.ofNat 13286912383668, Int.negSucc 7124191349159, Int.ofNat 1030896612316,
    Int.ofNat 3797500924895, Int.negSucc 6539914228185, Int.ofNat 7041440812594, Int.negSucc 5804866783383, Int.ofNat 3716730368216, Int.negSucc 1661286795585, Int.ofNat 215342134800, Int.ofNat 462580215242,
    Int.negSucc 542673226030, Int.ofNat 331979517451, Int.negSucc 93920937524, Int.negSucc 40336031429, Int.ofNat 63848605774, Int.negSucc 31396885862, Int.negSucc 3098345943, Int.ofNat 15744837158,
    Int.negSucc 10701285541, Int.ofNat 1284494935, Int.ofNat 3325600327, Int.negSucc 2502212718, Int.negSucc 107951027, Int.ofNat 1622621933, Int.negSucc 1259342906, Int.ofNat 282378700,
    Int.ofNat 459483091, Int.negSucc 704765324, Int.ofNat 585089269, Int.negSucc 541703309, Int.ofNat 410625754, Int.negSucc 114264026, Int.negSucc 148887221, Int.ofNat 562918150,
    Int.negSucc 645704725, Int.ofNat 350847271, Int.negSucc 114149321, Int.negSucc 388459451, Int.ofNat 519469633, Int.negSucc 82477957, Int.ofNat 60741082, Int.ofNat 253344573,
    Int.negSucc 272780959, Int.negSucc 435867790, Int.ofNat 117456383, Int.ofNat 291243696, Int.negSucc 75199188, Int.negSucc 88124495, Int.ofNat 124636885, Int.ofNat 48718369,
    Int.negSucc 96082577, Int.negSucc 69830665, Int.ofNat 10037731, Int.ofNat 41873129, Int.ofNat 30452746, Int.ofNat 1679920, Int.negSucc 11063709, Int.negSucc 7094500,
    Int.negSucc 5653506, Int.negSucc 2619533, Int.ofNat 1952449, Int.ofNat 937943, Int.ofNat 206591, Int.ofNat 708445, Int.negSucc 136131, Int.negSucc 43917,
    Int.ofNat 77610, Int.negSucc 79944, Int.ofNat 28449, Int.negSucc 8473, Int.negSucc 1560, Int.ofNat 2468, Int.negSucc 1591, Int.ofNat 711
],
  [
    Int.ofNat 6507868705411, Int.negSucc 11483188155669, Int.ofNat 7224212951431, Int.negSucc 1188954619536, Int.negSucc 5258481966270, Int.ofNat 10661353751362, Int.negSucc 13854602328576, Int.ofNat 14299515631582,
    Int.negSucc 12231376612969, Int.ofNat 8544551817963, Int.negSucc 4444714525916, Int.ofNat 1016521939315, Int.ofNat 1113266774694, Int.negSucc 1882903326468, Int.ofNat 1667443109793, Int.negSucc 1011422588590,
    Int.ofNat 373479537591, Int.ofNat 12681553803, Int.negSucc 132563715487, Int.ofNat 94254100142, Int.negSucc 18766820298, Int.negSucc 25136883418, Int.ofNat 27414408366, Int.negSucc 10117572817,
    Int.negSucc 4620179229, Int.ofNat 8164787169, Int.negSucc 4348402320, Int.negSucc 46647640, Int.ofNat 1616740787, Int.negSucc 670463165, Int.negSucc 451584419, Int.ofNat 752696643,
    Int.negSucc 222956330, Int.negSucc 470128286, Int.ofNat 685985875, Int.negSucc 651242873, Int.ofNat 389112352, Int.negSucc 44321833, Int.negSucc 141451309, Int.ofNat 445902638,
    Int.negSucc 558031937, Int.ofNat 344608095, Int.negSucc 181103392, Int.negSucc 272506551, Int.ofNat 529377442, Int.negSucc 179770045, Int.ofNat 85425048, Int.ofNat 205943897,
    Int.negSucc 394395662, Int.negSucc 284959245, Int.ofNat 288167942, Int.ofNat 195875831, Int.negSucc 153229298, Int.negSucc 15620192, Int.ofNat 134908990, Int.negSucc 7046177,
    Int.negSucc 108126361, Int.negSucc 49389738, Int.ofNat 35676206, Int.ofNat 48436666, Int.ofNat 12704429, Int.negSucc 5044218, Int.negSucc 6829897, Int.negSucc 10219735,
    Int.negSucc 4732735, Int.ofNat 1659103, Int.ofNat 281228, Int.ofNat 722554, Int.ofNat 1165140, Int.negSucc 277666, Int.ofNat 91612, Int.ofNat 68544,
    Int.negSucc 119343, Int.ofNat 55315, Int.negSucc 26501, Int.ofNat 5501, Int.negSucc 435, Int.negSucc 534, Int.ofNat 286, Int.negSucc 84
],
  [
    Int.ofNat 5668513157530, Int.negSucc 12019553862857, Int.ofNat 13704285162898, Int.negSucc 15457312709919, Int.ofNat 16175537722547, Int.negSucc 15062351848706, Int.ofNat 11976354670477, Int.negSucc 7499496434725,
    Int.ofNat 2702235191657, Int.ofNat 1286175834153, Int.negSucc 3700467905144, Int.ofNat 4374079307757, Int.negSucc 3698819221933, Int.ofNat 2368421737721, Int.negSucc 1051855413476, Int.ofNat 158389920258,
    Int.ofNat 225567667894, Int.negSucc 243756832796, Int.ofNat 112958496074, Int.ofNat 4180284362, Int.negSucc 46908195486, Int.ofNat 31931312146, Int.negSucc 2220634125, Int.negSucc 13801949728,
    Int.ofNat 11900994634, Int.negSucc 2667751029, Int.negSucc 3729884493, Int.ofNat 4332216794, Int.negSucc 1659116034, Int.negSucc 481805725, Int.ofNat 974366091, Int.negSucc 330868530,
    Int.negSucc 203346032, Int.ofNat 92082843, Int.ofNat 210476969, Int.negSucc 486306175, Int.ofNat 429638637, Int.negSucc 127294948, Int.negSucc 84662324, Int.ofNat 316543971,
    Int.negSucc 427345256, Int.ofNat 274165880, Int.negSucc 179671571, Int.negSucc 118429013, Int.ofNat 424788481, Int.negSucc 228745150, Int.ofNat 102317316, Int.ofNat 91261116,
    Int.negSucc 422303598, Int.negSucc 54804918, Int.ofNat 359114494, Int.ofNat 59474935, Int.negSucc 171686994, Int.ofNat 52026319, Int.ofNat 124465009, Int.negSucc 62163113,
    Int.negSucc 117010892, Int.negSucc 5637062, Int.ofNat 57128644, Int.ofNat 30170112, Int.ofNat 5288206, Int.negSucc 4355242, Int.negSucc 13191535, Int.negSucc 7571784,
    Int.ofNat 3767, Int.negSucc 389607, Int.ofNat 997458, Int.ofNat 1522130, Int.negSucc 59273, Int.ofNat 119401, Int.ofNat 65559, Int.negSucc 90020,
    Int.ofNat 17224, Int.negSucc 14404, Int.ofNat 5592, Int.negSucc 7299, Int.ofNat 5758, Int.negSucc 3675, Int.ofNat 1855, Int.negSucc 779
],
  [
    Int.negSucc 7066709209263, Int.ofNat 13299038440921, Int.negSucc 10892117927647, Int.ofNat 7217157546274, Int.negSucc 2804774623993, Int.negSucc 1622741001945, Int.ofNat 5282091381757, Int.negSucc 7534394578813,
    Int.ofNat 8089431627987, Int.negSucc 7104983401903, Int.ofNat 5124022257595, Int.negSucc 2865452120397, Int.ofNat 964764715944, Int.ofNat 222031053143, Int.negSucc 671334953481, Int.ofNat 604066282400,
    Int.negSucc 322985408097, Int.ofNat 66482483076, Int.ofNat 59961964005, Int.negSucc 68295726705, Int.ofNat 24069547329, Int.ofNat 13967550598, Int.negSucc 23457259118, Int.ofNat 12229553207,
    Int.ofNat 1676671630, Int.negSucc 7409387452, Int.ofNat 5050208489, Int.negSucc 205268793, Int.negSucc 2312463993, Int.ofNat 1959784420, Int.negSucc 341439523, Int.negSucc 650421247,
    Int.ofNat 590418481, Int.negSucc 150931175, Int.negSucc 173643065, Int.ofNat 86528533, Int.ofNat 124899586, Int.negSucc 185597590, Int.ofNat 127062222, Int.ofNat 25180746,
    Int.negSucc 212813719, Int.ofNat 190778301, Int.negSucc 159281420, Int.ofNat 57349530, Int.ofNat 229916931, Int.negSucc 209079962, Int.ofNat 76435751, Int.negSucc 51221128,
    Int.negSucc 322776840, Int.ofNat 160001692, Int.ofNat 338859356, Int.negSucc 74375741, Int.negSucc 158561563, Int.ofNat 130849176, Int.ofNat 83946057, Int.negSucc 130621884,
    Int.negSucc 81660574, Int.ofNat 40756894, Int.ofNat 46838021, Int.ofNat 21563131, Int.ofNat 3459412, Int.negSucc 15168393, Int.negSucc 11136796, Int.negSucc 1275599,
    Int.negSucc 2102097, Int.ofNat 429842, Int.ofNat 2405304, Int.ofNat 168507, Int.ofNat 46036, Int.ofNat 259405, Int.negSucc 127366, Int.negSucc 34742,
    Int.ofNat 30151, Int.negSucc 19254, Int.negSucc 4537, Int.ofNat 10268, Int.negSucc 8415, Int.ofNat 4656, Int.negSucc 2028, Int.ofNat 729
],
  [
    Int.negSucc 1912430802249, Int.ofNat 4534366384626, Int.negSucc 6413369664264, Int.ofNat 8792962328451, Int.negSucc 10800343077978, Int.ofNat 11651459654257, Int.negSucc 10923022420432, Int.ofNat 8703827888772,
    Int.negSucc 5555872292661, Int.ofNat 2296064619946, Int.ofNat 312581595968, Int.negSucc 1823661129899, Int.ofNat 2214818688482, Int.negSucc 1809117597148, Int.ofNat 1073083731291, Int.negSucc 404164389557,
    Int.ofNat 4861875663, Int.ofNat 120795187678, Int.negSucc 84419120425, Int.ofNat 9877764486, Int.ofNat 30909845006, Int.negSucc 28257249141, Int.ofNat 6240403612, Int.ofNat 10009919965,
    Int.negSucc 11742704448, Int.ofNat 4584518434, Int.ofNat 2348977918, Int.negSucc 4237120409, Int.ofNat 2297639727, Int.ofNat 253070212, Int.negSucc 1239726017, Int.ofNat 742274795,
    Int.ofNat 19072240, Int.negSucc 311023011, Int.ofNat 74575233, Int.ofNat 230606494, Int.negSucc 250266764, Int.ofNat 45689506, Int.ofNat 155982538, Int.negSucc 301758865,
    Int.ofNat 144341534, Int.ofNat 19255597, Int.negSucc 111011574, Int.ofNat 245432998, Int.negSucc 17373092, Int.negSucc 163267768, Int.ofNat 37769342, Int.negSucc 164632308,
    Int.negSucc 167008948, Int.ofNat 350168921, Int.ofNat 228910048, Int.negSucc 216933379, Int.negSucc 57899715, Int.ofNat 182566127, Int.negSucc 17129065, Int.negSucc 144172796,
    Int.negSucc 27172947, Int.ofNat 53087432, Int.ofNat 47677366, Int.ofNat 12485723, Int.negSucc 13969193, Int.negSucc 11492271, Int.negSucc 5152025, Int.negSucc 4355329,
    Int.ofNat 301701, Int.ofNat 2209568, Int.ofNat 657095, Int.ofNat 398500, Int.ofNat 153665, Int.negSucc 12226, Int.negSucc 67352, Int.negSucc 2064,
    Int.ofNat 13560, Int.negSucc 29130, Int.ofNat 19605, Int.negSucc 9416, Int.ofNat 2779, Int.negSucc 177, Int.negSucc 372, Int.ofNat 283
],
  [
    Int.ofNat 7914075325419, Int.negSucc 15116842769324, Int.ofNat 13085473296599, Int.negSucc 10026346319001, Int.ofNat 6378813175977, Int.negSucc 2662710201197, Int.negSucc 605426191240, Int.ofNat 3006028818531,
    Int.negSucc 4303082063752, Int.ofNat 4498055730868, Int.negSucc 3824342195611, Int.ofNat 2671285092415, Int.negSucc 1458588906093, Int.ofNat 507004045486, Int.ofNat 39955027639, Int.negSucc 216696522760,
    Int.ofNat 166442717898, Int.negSucc 48635319948, Int.negSucc 32491742837, Int.ofNat 48061039599, Int.negSucc 22424245015, Int.negSucc 7013587745, Int.ofNat 18475382647, Int.negSucc 12255053021,
    Int.ofNat 642932922, Int.ofNat 6042544416, Int.negSucc 5275948661, Int.ofNat 1026680109, Int.ofNat 2155109378, Int.negSucc 2504685274, Int.ofNat 998249607, Int.ofNat 403869119,
    Int.negSucc 879908692, Int.ofNat 630560551, Int.negSucc 240393018, Int.ofNat 164116928, Int.negSucc 179506476, Int.ofNat 72986468, Int.ofNat 71255633, Int.negSucc 411859317,
    Int.ofNat 423831134, Int.negSucc 203262593, Int.ofNat 25113494, Int.ofNat 370848222, Int.negSucc 316233249, Int.negSucc 32717161, Int.negSucc 7032053, Int.negSucc 277726607,
    Int.ofNat 85158832, Int.ofNat 428656935, Int.ofNat 6482116, Int.negSucc 238779982, Int.ofNat 70617676, Int.ofNat 151110600, Int.negSucc 96724637, Int.negSucc 130139272,
    Int.ofNat 21549918, Int.ofNat 73170003, Int.ofNat 29593851, Int.negSucc 6568820, Int.negSucc 12425157, Int.negSucc 9581626, Int.negSucc 5339252, Int.negSucc 1339385,
    Int.ofNat 946451, Int.ofNat 2129081, Int.ofNat 449270, Int.negSucc 62009, Int.ofNat 498869, Int.negSucc 327715, Int.negSucc 6594, Int.ofNat 113853,
    Int.negSucc 125814, Int.ofNat 65667, Int.negSucc 19321, Int.negSucc 2245, Int.ofNat 6589, Int.negSucc 4751, Int.ofNat 2371, Int.negSucc 942
],
  [
    Int.negSucc 5594394138669, Int.ofNat 9503558340651, Int.negSucc 4986834554393, Int.negSucc 945435745526, Int.ofNat 6518758889807, Int.negSucc 10223536111605, Int.ofNat 11295065998973, Int.negSucc 9877314045474,
    Int.ofNat 6838378031033, Int.negSucc 3353765957006, Int.ofNat 450784843055, Int.ofNat 1300362556165, Int.negSucc 1859356192271, Int.ofNat 1572529854495, Int.negSucc 926504137812, Int.ofNat 322648234903,
    Int.ofNat 37527158214, Int.negSucc 146438741428, Int.ofNat 104947890051, Int.negSucc 26910216312, Int.negSucc 20346358787, Int.ofNat 25230461581, Int.negSucc 8123043275, Int.negSucc 7262242094,
    Int.ofNat 10909040870, Int.negSucc 5613757208, Int.negSucc 703360724, Int.ofNat 3198541912, Int.negSucc 1970229049, Int.negSucc 411036335, Int.ofNat 1508775331, Int.negSucc 1104692902,
    Int.ofNat 21285867, Int.ofNat 808475591, Int.negSucc 884316275, Int.ofNat 646611005, Int.negSucc 290645994, Int.negSucc 66573561, Int.ofNat 173841743, Int.negSucc 456668035,
    Int.ofNat 512936637, Int.negSucc 300177069, Int.ofNat 177302612, Int.ofNat 311156147, Int.negSucc 480591426, Int.ofNat 132924326, Int.negSucc 121016838, Int.negSucc 257006655,
    Int.ofNat 316107088, Int.ofNat 322902043, Int.negSucc 176029656, Int.negSucc 168401017, Int.ofNat 167357270, Int.ofNat 78936284, Int.negSucc 168133765, Int.negSucc 77429201,
    Int.ofNat 76701945, Int.ofNat 61090403, Int.ofNat 6703441, Int.negSucc 13450422, Int.negSucc 12015799, Int.negSucc 6516917, Int.negSucc 4686605, Int.ofNat 26249,
    Int.ofNat 3227151, Int.ofNat 177948, Int.ofNat 223492, Int.ofNat 970390, Int.negSucc 679330, Int.ofNat 87475, Int.ofNat 174275, Int.negSucc 225946,
    Int.ofNat 120704, Int.negSucc 34149, Int.negSucc 6249, Int.ofNat 13360, Int.negSucc 9004, Int.ofNat 4181, Int.negSucc 1505, Int.ofNat 432
]
]

private def st_HH_ccc4_p4 : List (List Int) := [
  [
    Int.ofNat 411203222457, Int.ofNat 368893910638, Int.negSucc 3388104838209, Int.ofNat 6834838739886, Int.negSucc 9121638999231, Int.ofNat 9193787701361, Int.negSucc 6963444848014, Int.ofNat 3269077269836,
    Int.ofNat 574570936377, Int.negSucc 3381845437666, Int.ofNat 4551763529253, Int.negSucc 4191229827095, Int.ofNat 2907509948772, Int.negSucc 1438241774655, Int.ofNat 322947177308, Int.ofNat 240905032613,
    Int.negSucc 348174844893, Int.ofNat 224838948928, Int.negSucc 72504269607, Int.negSucc 10190211374, Int.ofNat 20725733604, Int.negSucc 339444683, Int.negSucc 14367119658, Int.ofNat 12620784887,
    Int.negSucc 2129207274, Int.negSucc 5658784508, Int.ofNat 6407739328, Int.negSucc 2773883275, Int.negSucc 765138167, Int.ofNat 1664944221, Int.negSucc 763395576, Int.negSucc 356510064,
    Int.ofNat 609497730, Int.negSucc 6554923, Int.negSucc 547640475, Int.ofNat 791255811, Int.negSucc 588113116, Int.ofNat 76720332, Int.ofNat 190067534, Int.negSucc 487072926,
    Int.ofNat 557394994, Int.negSucc 300872637, Int.ofNat 203572519, Int.ofNat 208991445, Int.negSucc 492609524, Int.ofNat 212118951, Int.negSucc 168236877, Int.negSucc 155114947,
    Int.ofNat 424692335, Int.ofNat 123314367, Int.negSucc 295602661, Int.negSucc 16479268, Int.ofNat 207457427, Int.negSucc 49198973, Int.negSucc 176149804, Int.ofNat 2162423,
    Int.ofNat 97647988, Int.ofNat 40523782, Int.negSucc 16724020, Int.negSucc 15737939, Int.negSucc 3505346, Int.negSucc 10192455, Int.negSucc 2738070, Int.ofNat 5910784,
    Int.negSucc 973060, Int.ofNat 124892, Int.ofNat 2347099, Int.negSucc 1330780, Int.ofNat 7250, Int.ofNat 520353, Int.negSucc 482920, Int.ofNat 183805,
    Int.ofNat 2463, Int.negSucc 57677, Int.ofNat 44603, Int.negSucc 20826, Int.ofNat 6357, Int.negSucc 845, Int.negSucc 384, Int.ofNat 348
],
  [
    Int.ofNat 1422222958716, Int.negSucc 2801039269607, Int.ofNat 2520351869048, Int.negSucc 1676438465673, Int.ofNat 54550526803, Int.ofNat 2197623585040, Int.negSucc 4536197953406, Int.ofNat 6238944009056,
    Int.negSucc 6752718097958, Int.ofNat 5962075923141, Int.negSucc 4231638292016, Int.ofNat 2208815334078, Int.negSucc 517300158487, Int.negSucc 490514988382, Int.ofNat 805495478488, Int.negSucc 662878565271,
    Int.ofNat 361559538559, Int.negSucc 115545610719, Int.negSucc 295370897, Int.ofNat 16161017274, Int.ofNat 3773785550, Int.negSucc 14986770196, Int.ofNat 8720149389, Int.ofNat 3355869680,
    Int.negSucc 8894047484, Int.ofNat 5838103245, Int.ofNat 366677022, Int.negSucc 4067282273, Int.ofNat 3547389383, Int.negSucc 1102972839, Int.negSucc 815995118, Int.ofNat 1134006800,
    Int.negSucc 458717549, Int.negSucc 24012710, Int.ofNat 73204101, Int.ofNat 232772917, Int.negSucc 465899055, Int.ofNat 276952433, Int.negSucc 43765207, Int.negSucc 268935374,
    Int.ofNat 482986758, Int.negSucc 316907301, Int.ofNat 239997145, Int.ofNat 26939824, Int.negSucc 379549643, Int.ofNat 263551978, Int.negSucc 201179044, Int.ofNat 25962243,
    Int.ofNat 378781777, Int.negSucc 146626932, Int.negSucc 244065789, Int.ofNat 128783909, Int.ofNat 147357734, Int.negSucc 141190097, Int.negSucc 150435004, Int.ofNat 89463620,
    Int.ofNat 103664424, Int.negSucc 18039461, Int.negSucc 16206433, Int.ofNat 477311, Int.negSucc 20596328, Int.negSucc 2567018, Int.ofNat 9146104, Int.negSucc 5364499,
    Int.ofNat 1397751, Int.ofNat 4685039, Int.negSucc 3216267, Int.ofNat 469913, Int.ofNat 1037184, Int.negSucc 1107504, Int.ofNat 468758, Int.negSucc 9349,
    Int.negSucc 144880, Int.ofNat 120614, Int.negSucc 60432, Int.ofNat 20819, Int.negSucc 4393, Int.negSucc 51, Int.ofNat 535, Int.negSucc 287
],
  [
    Int.ofNat 831586722570, Int.negSucc 2124307032886, Int.ofNat 3386866241893, Int.negSucc 5102272912188, Int.ofNat 6749280606177, Int.negSucc 7760438440711, Int.ofNat 7707204087574, Int.negSucc 6478708658386,
    Int.ofNat 4353589367629, Int.negSucc 1908246958643, Int.negSucc 212784884283, Int.ofNat 1550691314697, Int.negSucc 1985451747864, Int.ofNat 1718914516434, Int.negSucc 1120406512777, Int.ofNat 533999058016,
    Int.negSucc 150695247625, Int.negSucc 8961815697, Int.ofNat 27836220300, Int.negSucc 2787651508, Int.negSucc 10344861963, Int.ofNat 3869554201, Int.ofNat 7022458243, Int.negSucc 9527542176,
    Int.ofNat 3642513771, Int.ofNat 3190040770, Int.negSucc 5321855470, Int.ofNat 2675831315, Int.ofNat 908670815, Int.negSucc 2488558250, Int.ofNat 1698541673, Int.negSucc 75841484,
    Int.negSucc 779114999, Int.ofNat 693922578, Int.negSucc 163478665, Int.negSucc 188289194, Int.ofNat 81583713, Int.ofNat 75422515, Int.negSucc 174747893, Int.ofNat 150533243,
    Int.ofNat 115356097, Int.negSucc 167765758, Int.ofNat 199205211, Int.negSucc 195794333, Int.negSucc 108428244, Int.ofNat 192990530, Int.negSucc 128921491, Int.ofNat 171679154,
    Int.ofNat 170983380, Int.negSucc 301021102, Int.negSucc 127513821, Int.ofNat 245017954, Int.ofNat 38167522, Int.negSucc 247769445, Int.negSucc 20901699, Int.ofNat 153671195,
    Int.ofNat 21417690, Int.negSucc 17141560, Int.negSucc 5797237, Int.negSucc 27603956, Int.ofNat 2146354, Int.ofNat 7147737, Int.negSucc 10062467, Int.ofNat 5284388,
    Int.ofNat 5087777, Int.negSucc 4788036, Int.ofNat 1779283, Int.ofNat 788180, Int.negSucc 1478290, Int.ofNat 853229, Int.negSucc 211605, Int.negSucc 100792,
    Int.ofNat 144545, Int.negSucc 96893, Int.ofNat 49605, Int.negSucc 22556, Int.ofNat 9886, Int.negSucc 4263, Int.ofNat 1759, Int.negSucc 668
],
  [
    Int.negSucc 1883281395336, Int.ofNat 3851359342584, Int.negSucc 4005981247606, Int.ofNat 3981941484313, Int.negSucc 3513397333291, Int.ofNat 2466832125919, Int.negSucc 937839579884, Int.negSucc 758522701250,
    Int.ofNat 2204596826637, Int.negSucc 3051810961543, Int.ofNat 3161992431252, Int.negSucc 2648971146852, Int.ofNat 1804913073301, Int.negSucc 957145727654, Int.ofNat 335144743116, Int.negSucc 9261704823,
    Int.negSucc 82620606440, Int.ofNat 58230739374, Int.negSucc 15143590005, Int.negSucc 3228907049, Int.negSucc 445366804, Int.ofNat 7452003258, Int.negSucc 6509450885, Int.negSucc 453821458,
    Int.ofNat 5722250542, Int.negSucc 5294193150, Int.ofNat 946275176, Int.ofNat 2732856580, Int.negSucc 3207276764, Int.ofNat 1278096905, Int.ofNat 837576984, Int.negSucc 1449442327,
    Int.ofNat 820191098, Int.ofNat 31333409, Int.negSucc 421819748, Int.ofNat 155004967, Int.ofNat 106348689, Int.negSucc 136631885, Int.ofNat 21957250, Int.ofNat 297476673,
    Int.negSucc 241899906, Int.ofNat 70709077, Int.ofNat 54387011, Int.negSucc 337513737, Int.ofNat 195418993, Int.ofNat 98045736, Int.negSucc 79596972, Int.ofNat 269703898,
    Int.negSucc 70575153, Int.negSucc 395278945, Int.ofNat 137925203, Int.ofNat 242829972, Int.negSucc 191926494, Int.negSucc 167222013, Int.ofNat 107418799, Int.ofNat 102267535,
    Int.ofNat 6977727, Int.negSucc 30852929, Int.negSucc 30509225, Int.ofNat 9184477, Int.ofNat 2055573, Int.negSucc 13967253, Int.ofNat 9167839, Int.ofNat 4629587,
    Int.negSucc 5526194, Int.ofNat 3036297, Int.ofNat 224253, Int.negSucc 1467292, Int.ofNat 993240, Int.negSucc 366540, Int.ofNat 17623, Int.ofNat 70105,
    Int.negSucc 69727, Int.ofNat 56469, Int.negSucc 42769, Int.ofNat 28596, Int.negSucc 16254, Int.ofNat 7815, Int.negSucc 3203, Int.ofNat 1130
],
  [
    Int.negSucc 209563425863, Int.ofNat 631011143939, Int.negSucc 1242565129563, Int.ofNat 2166731908844, Int.negSucc 3227720998318, Int.ofNat 4166056661333, Int.negSucc 4700445794383, Int.ofNat 4632542072032,
    Int.negSucc 3940004295757, Int.ofNat 2801627339779, Int.negSucc 1530128999172, Int.ofNat 445532478080, Int.ofNat 247962589362, Int.negSucc 518085411642, Int.ofNat 477410121933, Int.negSucc 297700148228,
    Int.ofNat 122980350042, Int.negSucc 21524562320, Int.negSucc 8669694189, Int.ofNat 3664105589, Int.ofNat 3991441573, Int.negSucc 2504705178, Int.negSucc 3674144852, Int.ofNat 6398281034,
    Int.negSucc 3596206014, Int.negSucc 1285933700, Int.ofNat 3706519055, Int.negSucc 2422563636, Int.negSucc 388297139, Int.ofNat 2218142602, Int.negSucc 1846496108, Int.ofNat 326839745,
    Int.ofNat 897881237, Int.negSucc 1219336249, Int.ofNat 653397178, Int.negSucc 143088534, Int.negSucc 102099655, Int.ofNat 187906572, Int.negSucc 59245982, Int.ofNat 278048015,
    Int.negSucc 368841080, Int.ofNat 236828178, Int.negSucc 163991349, Int.negSucc 287568621, Int.ofNat 469242687, Int.negSucc 166810702, Int.ofNat 78990031, Int.ofNat 281712261,
    Int.negSucc 402840733, Int.negSucc 159025651, Int.ofNat 322982808, Int.negSucc 6525553, Int.negSucc 224205166, Int.negSucc 41957940, Int.ofNat 139969497, Int.ofNat 97237721,
    Int.negSucc 60605244, Int.negSucc 49094916, Int.ofNat 26262040, Int.negSucc 6635577, Int.negSucc 18484761, Int.ofNat 14774937, Int.ofNat 2526051, Int.negSucc 6192488,
    Int.ofNat 5146254, Int.negSucc 660197, Int.negSucc 1633382, Int.ofNat 1362409, Int.negSucc 603322, Int.ofNat 111200, Int.ofNat 35104, Int.negSucc 63222,
    Int.ofNat 68202, Int.negSucc 61172, Int.ofNat 43903, Int.negSucc 25145, Int.ofNat 11649, Int.negSucc 4408, Int.ofNat 1360, Int.negSucc 334
],
  [
    Int.ofNat 3724357829969, Int.negSucc 7112560446299, Int.ofNat 6193393871676, Int.negSucc 4916070584740, Int.ofNat 3541234845788, Int.negSucc 2267440250180, Int.ofNat 1190296280547, Int.negSucc 325409075559,
    Int.negSucc 335921959124, Int.ofNat 788772572914, Int.negSucc 1015743687811, Int.ofNat 1018767296864, Int.negSucc 844386404845, Int.ofNat 580712365798, Int.negSucc 323407443882, Int.ofNat 137955805153,
    Int.negSucc 40398358507, Int.ofNat 7683868458, Int.negSucc 3876509324, Int.ofNat 3495872971, Int.ofNat 647860425, Int.negSucc 4751937137, Int.ofNat 4178182931, Int.ofNat 142842463,
    Int.negSucc 4129427330, Int.ofNat 4551823145, Int.negSucc 1842302480, Int.negSucc 1078525887, Int.ofNat 2114559866, Int.negSucc 966154062, Int.negSucc 646358698, Int.ofNat 1298418046,
    Int.negSucc 790609989, Int.negSucc 344824664, Int.ofNat 937345786, Int.negSucc 895160354, Int.ofNat 456206751, Int.ofNat 136897357, Int.negSucc 262119807, Int.ofNat 365339954,
    Int.negSucc 380162738, Int.ofNat 187390158, Int.negSucc 226394410, Int.negSucc 41419452, Int.ofNat 357715062, Int.negSucc 237189489, Int.ofNat 241056167, Int.ofNat 1990298,
    Int.negSucc 371209576, Int.ofNat 126623179, Int.ofNat 226000100, Int.negSucc 133776033, Int.negSucc 212936778, Int.ofNat 76431364, Int.ofNat 204297844, Int.negSucc 34667463,
    Int.negSucc 87412251, Int.ofNat 30022122, Int.negSucc 7704683, Int.negSucc 19450891, Int.ofNat 17710170, Int.negSucc 2945148, Int.negSucc 3214068, Int.ofNat 6869870,
    Int.negSucc 3118562, Int.negSucc 264280, Int.ofNat 1271408, Int.negSucc 1201796, Int.ofNat 703626, Int.negSucc 251337, Int.negSucc 58893, Int.ofNat 182794,
    Int.negSucc 166867, Int.ofNat 98387, Int.negSucc 39555, Int.ofNat 8554, Int.ofNat 1808, Int.negSucc 2961, Int.ofNat 1801, Int.negSucc 787
],
  [
    Int.negSucc 5767367828015, Int.ofNat 10220931010592, Int.negSucc 6722175852860, Int.ofNat 2181892832740, Int.ofNat 2022245290405, Int.negSucc 4802086229705, Int.ofNat 5709387253003, Int.negSucc 4980975607201,
    Int.ofNat 3310053470247, Int.negSucc 1488826533862, Int.ofNat 102443374013, Int.ofNat 613937502556, Int.negSucc 738588950795, Int.ofNat 518807735841, Int.negSucc 211943966131, Int.negSucc 15676610037,
    Int.ofNat 112502609152, Int.negSucc 108310951096, Int.ofNat 61422211851, Int.negSucc 18523819187, Int.negSucc 1714261015, Int.ofNat 2863997878, Int.ofNat 2476335663, Int.negSucc 5046467853,
    Int.ofNat 2737240528, Int.ofNat 1430007211, Int.negSucc 3716921538, Int.ofNat 3114643232, Int.negSucc 792229504, Int.negSucc 1030695311, Int.ofNat 1332775690, Int.negSucc 576939325,
    Int.negSucc 365036423, Int.ofNat 517754366, Int.negSucc 115293393, Int.negSucc 374244970, Int.ofNat 644951009, Int.negSucc 317775631, Int.negSucc 21028992, Int.ofNat 285123154,
    Int.negSucc 454631093, Int.ofNat 217428782, Int.negSucc 123144737, Int.ofNat 8004998, Int.ofNat 262330562, Int.negSucc 198037824, Int.ofNat 130440540, Int.negSucc 87213647,
    Int.negSucc 223109811, Int.ofNat 279920658, Int.ofNat 130641490, Int.negSucc 322678653, Int.negSucc 71339916, Int.ofNat 250354854, Int.ofNat 57119624, Int.negSucc 96916307,
    Int.negSucc 15424871, Int.ofNat 1373392, Int.negSucc 4412173, Int.ofNat 7300871, Int.negSucc 7427442, Int.ofNat 4159493, Int.ofNat 5392380, Int.negSucc 5507182,
    Int.ofNat 2966906, Int.negSucc 249442, Int.negSucc 1711927, Int.ofNat 1959020, Int.negSucc 1123128, Int.ofNat 132329, Int.ofNat 380319, Int.negSucc 409031,
    Int.ofNat 234844, Int.negSucc 76729, Int.negSucc 507, Int.ofNat 19299, Int.negSucc 15091, Int.ofNat 7756, Int.negSucc 3119, Int.ofNat 1040
],
  [
    Int.ofNat 4237918642288, Int.negSucc 7037136416561, Int.ofNat 3294528292147, Int.ofNat 1293488257085, Int.negSucc 5034308039610, Int.ofNat 6719069527341, Int.negSucc 6064991179186, Int.ofNat 3705356475114,
    Int.negSucc 784909585138, Int.negSucc 1594842490515, Int.ofNat 2803501101448, Int.negSucc 2812980590479, Int.ofNat 2039683296950, Int.negSucc 1041061459385, Int.ofNat 244478482618, Int.ofNat 176664452129,
    Int.negSucc 271511073979, Int.ofNat 193081065878, Int.negSucc 83441823242, Int.ofNat 14945275241, Int.ofNat 5613955377, Int.negSucc 2459247490, Int.negSucc 2157709711, Int.ofNat 953213013,
    Int.ofNat 2700873824, Int.negSucc 3767515111, Int.ofNat 1584669982, Int.ofNat 1474339749, Int.negSucc 2799578060, Int.ofNat 1893293688, Int.negSucc 236669554, Int.negSucc 924985087,
    Int.ofNat 872771920, Int.negSucc 238326564, Int.negSucc 210327384, Int.ofNat 331896105, Int.ofNat 51479652, Int.negSucc 296497606, Int.ofNat 294205610, Int.negSucc 219736473,
    Int.negSucc 152134733, Int.ofNat 274223805, Int.negSucc 248184973, Int.ofNat 275918410, Int.ofNat 22742283, Int.negSucc 252838468, Int.ofNat 204563464, Int.negSucc 248331367,
    Int.ofNat 21988673, Int.ofNat 414014304, Int.negSucc 241859332, Int.negSucc 269392666, Int.ofNat 204617638, Int.ofNat 159666758, Int.negSucc 33912029, Int.negSucc 87605389,
    Int.negSucc 20335008, Int.ofNat 41994625, Int.negSucc 10398796, Int.negSucc 19577748, Int.ofNat 20380445, Int.negSucc 784302, Int.negSucc 7967644, Int.ofNat 8794163,
    Int.negSucc 3580977, Int.negSucc 2232502, Int.ofNat 4047557, Int.negSucc 2542275, Int.ofNat 318934, Int.ofNat 830117, Int.negSucc 849338, Int.ofNat 432143,
    Int.negSucc 91165, Int.negSucc 49402, Int.ofNat 63497, Int.negSucc 38767, Int.ofNat 16867, Int.negSucc 5647, Int.ofNat 1452, Int.negSucc 259
]
]

private def st_HH_ccc4_p5 : List (List Int) := [
  [
    Int.negSucc 1176559100461, Int.ofNat 1766591290217, Int.negSucc 341744839366, Int.negSucc 1105204980256, Int.ofNat 1730040640641, Int.negSucc 1117113124691, Int.negSucc 515914697549, Int.ofNat 2461614959633,
    Int.negSucc 3908931756240, Int.ofNat 4339840779165, Int.negSucc 3728145168450, Int.ofNat 2466106814808, Int.negSucc 1106643241871, Int.ofNat 86908462725, Int.ofNat 421868922950, Int.negSucc 499369014298,
    Int.ofNat 349378042657, Int.negSucc 162856682079, Int.ofNat 40977151484, Int.ofNat 4435661967, Int.negSucc 6825412123, Int.ofNat 247909345, Int.ofNat 1178277083, Int.ofNat 1132238338,
    Int.negSucc 1730211857, Int.negSucc 363230087, Int.ofNat 2664364118, Int.negSucc 2825741973, Int.ofNat 847724786, Int.ofNat 1118718964, Int.negSucc 1845276240, Int.ofNat 1089317131,
    Int.ofNat 34490523, Int.negSucc 495694876, Int.ofNat 430472873, Int.ofNat 96034818, Int.negSucc 308601718, Int.ofNat 132905150, Int.ofNat 38529506, Int.negSucc 388466012,
    Int.ofNat 353375284, Int.negSucc 109742170, Int.negSucc 4952056, Int.ofNat 330355543, Int.negSucc 381649860, Int.ofNat 75656587, Int.ofNat 22641700, Int.negSucc 239110866,
    Int.ofNat 374169204, Int.ofNat 74198078, Int.negSucc 375997669, Int.ofNat 5239295, Int.ofNat 248710604, Int.ofNat 88112886, Int.negSucc 141510058, Int.negSucc 76356325,
    Int.ofNat 84955188, Int.negSucc 12603323, Int.negSucc 35640808, Int.ofNat 36491983, Int.negSucc 10822144, Int.negSucc 8328505, Int.ofNat 18159685, Int.negSucc 11634229,
    Int.negSucc 1276968, Int.ofNat 7633715, Int.negSucc 5824649, Int.ofNat 1190785, Int.ofNat 1575478, Int.negSucc 1788825, Int.ofNat 895909, Int.negSucc 132238,
    Int.negSucc 167763, Int.ofNat 173135, Int.negSucc 97062, Int.ofNat 38244, Int.negSucc 10713, Int.ofNat 1709, Int.ofNat 194, Int.negSucc 269
],
  [
    Int.negSucc 1653306790993, Int.ofNat 2750820143255, Int.negSucc 1196937027026, Int.negSucc 1020712596501, Int.ofNat 3382381108930, Int.negSucc 5286318644036, Int.ofNat 6220419694187, Int.negSucc 5947848173399,
    Int.ofNat 4608872478431, Int.negSucc 2672745867222, Int.ofNat 745699872699, Int.ofNat 669792084230, Int.negSucc 1348101650569, Int.ofNat 1366390122066, Int.negSucc 996291814681, Int.ofNat 537794461145,
    Int.negSucc 191038185930, Int.ofNat 15877170679, Int.ofNat 29178438348, Int.negSucc 17003757995, Int.ofNat 240375906, Int.ofNat 4196422653, Int.negSucc 1141427722, Int.negSucc 840415934,
    Int.negSucc 251938637, Int.ofNat 1681246821, Int.negSucc 1178771142, Int.negSucc 942621831, Int.ofNat 2280105324, Int.negSucc 1918438210, Int.ofNat 292323583, Int.ofNat 1114629015,
    Int.negSucc 1276980536, Int.ofNat 744438457, Int.ofNat 76514181, Int.negSucc 367741170, Int.ofNat 174784558, Int.negSucc 53178869, Int.negSucc 150537594, Int.negSucc 4683176,
    Int.ofNat 217115088, Int.negSucc 144962950, Int.ofNat 185267889, Int.ofNat 10871274, Int.negSucc 288558080, Int.ofNat 162661337, Int.negSucc 82996558, Int.negSucc 4102810,
    Int.ofNat 286931582, Int.negSucc 174722800, Int.negSucc 314343792, Int.ofNat 236408369, Int.ofNat 275267532, Int.negSucc 164755336, Int.negSucc 133729462, Int.ofNat 83252593,
    Int.ofNat 616338, Int.negSucc 22941661, Int.ofNat 25588845, Int.negSucc 21782482, Int.ofNat 5108551, Int.ofNat 20740064, Int.negSucc 22285278, Int.ofNat 4136871,
    Int.ofNat 10014053, Int.negSucc 10600187, Int.ofNat 3680606, Int.ofNat 1821774, Int.negSucc 3038386, Int.ofNat 1800694, Int.negSucc 419422, Int.negSucc 226023,
    Int.ofNat 304670, Int.negSucc 190132, Int.ofNat 84366, Int.negSucc 29485, Int.ofNat 8627, Int.negSucc 2296, Int.ofNat 634, Int.negSucc 200
],
  [
    Int.ofNat 3193189428056, Int.negSucc 5293437192316, Int.ofNat 2434158284402, Int.ofNat 1110099392680, Int.negSucc 4049742781989, Int.ofNat 5408277271796, Int.negSucc 4883149368453, Int.ofNat 2895482804051,
    Int.negSucc 334798867538, Int.negSucc 1859600980667, Int.ofNat 3072551095424, Int.negSucc 3184328767243, Int.ofNat 2497126874599, Int.negSucc 1501058899473, Int.ofNat 623211162653, Int.negSucc 79627209490,
    Int.negSucc 130430835209, Int.ofNat 132572876628, Int.negSucc 65176164743, Int.ofNat 12222912324, Int.ofNat 6029525018, Int.negSucc 3873447481, Int.negSucc 746215475, Int.ofNat 1140853029,
    Int.ofNat 330945276, Int.negSucc 609964160, Int.negSucc 654512894, Int.ofNat 1295177945, Int.negSucc 495658816, Int.negSucc 988375335, Int.ofNat 1761986557, Int.negSucc 1043749652,
    Int.negSucc 145481473, Int.ofNat 1075521169, Int.negSucc 1085888243, Int.ofNat 433181648, Int.ofNat 34107161, Int.negSucc 369762849, Int.ofNat 280020656, Int.negSucc 87505625,
    Int.ofNat 160970599, Int.negSucc 76665539, Int.ofNat 84675794, Int.negSucc 89443580, Int.negSucc 205985795, Int.ofNat 279007693, Int.negSucc 122248546, Int.ofNat 64415608,
    Int.ofNat 200808185, Int.negSucc 463113515, Int.negSucc 12134906, Int.ofNat 487618642, Int.negSucc 104591954, Int.negSucc 206607202, Int.ofNat 56415288, Int.ofNat 449028,
    Int.ofNat 24330844, Int.ofNat 6787673, Int.negSucc 51875769, Int.ofNat 36591518, Int.ofNat 19764279, Int.negSucc 38255409, Int.ofNat 14884584, Int.ofNat 10582887,
    Int.negSucc 15860928, Int.ofNat 6884351, Int.ofNat 1820141, Int.negSucc 4237003, Int.ofNat 2609145, Int.negSucc 601852, Int.negSucc 312670, Int.ofNat 396092,
    Int.negSucc 230008, Int.ofNat 98502, Int.negSucc 38998, Int.ofNat 17563, Int.negSucc 9035, Int.ofNat 4541, Int.negSucc 2017, Int.ofNat 771
],
  [
    Int.negSucc 2969189047031, Int.ofNat 5171678244245, Int.negSucc 3237716702794, Int.ofNat 1043382616451, Int.ofNat 430007336285, Int.negSucc 610205255528, Int.negSucc 422214940249, Int.ofNat 2038630670034,
    Int.negSucc 3426593721544, Int.ofNat 3994694750709, Int.negSucc 3605016802903, Int.ofNat 2545512758650, Int.negSucc 1305283247380, Int.ofNat 310127893918, Int.ofNat 242011542344, Int.negSucc 388769975174,
    Int.ofNat 300311268015, Int.negSucc 151288803354, Int.ofNat 43986836963, Int.ofNat 442625717, Int.negSucc 5689186337, Int.ofNat 297060445, Int.ofNat 1865495669, Int.negSucc 796721969,
    Int.negSucc 213946032, Int.negSucc 220799055, Int.ofNat 600177360, Int.negSucc 63417314, Int.negSucc 773519401, Int.ofNat 992774266, Int.negSucc 30859519, Int.negSucc 950226340,
    Int.ofNat 1287753921, Int.negSucc 715525431, Int.negSucc 309717436, Int.ofNat 750708873, Int.negSucc 772344348, Int.ofNat 352634297, Int.ofNat 92011892, Int.negSucc 100302895,
    Int.ofNat 174123824, Int.negSucc 158166841, Int.ofNat 104470400, Int.negSucc 287465819, Int.ofNat 173989815, Int.ofNat 159563507, Int.negSucc 229763301, Int.ofNat 327526645,
    Int.negSucc 274361106, Int.negSucc 335640854, Int.ofNat 509232301, Int.ofNat 96715908, Int.negSucc 254821621, Int.negSucc 19693432, Int.negSucc 7533621, Int.ofNat 85560842,
    Int.ofNat 4176310, Int.negSucc 104506646, Int.ofNat 72481763, Int.ofNat 29554903, Int.negSucc 66804427, Int.ofNat 31173157, Int.ofNat 13564972, Int.negSucc 26297683,
    Int.ofNat 12869366, Int.ofNat 2199049, Int.negSucc 6804974, Int.ofNat 4077642, Int.negSucc 642997, Int.negSucc 747045, Int.ofNat 671449, Int.negSucc 276132,
    Int.ofNat 51592, Int.ofNat 5700, Int.negSucc 3055, Int.negSucc 3704, Int.ofNat 4491, Int.negSucc 2743, Int.ofNat 1204, Int.negSucc 419
],
  [
    Int.ofNat 2622249586929, Int.negSucc 4832174371418, Int.ofNat 3816810388904, Int.negSucc 2727289399572, Int.ofNat 2081581000157, Int.negSucc 2087118846829, Int.ofNat 2544633590696, Int.negSucc 2998012302560,
    Int.ofNat 3020999151589, Int.negSucc 2453869351911, Int.ofNat 1460463760319, Int.negSucc 396722420883, Int.negSucc 399673919436, Int.ofNat 768441666607, Int.negSucc 755906274636, Int.ofNat 533942754317,
    Int.negSucc 281119092707, Int.ofNat 103064226014, Int.negSucc 19217505818, Int.negSucc 2229422520, Int.ofNat 282190122, Int.ofNat 2496982913, Int.negSucc 1785345552, Int.ofNat 131186225,
    Int.ofNat 270297648, Int.negSucc 107309138, Int.ofNat 312026645, Int.negSucc 612072079, Int.ofNat 583193723, Int.ofNat 215686317, Int.negSucc 789735168, Int.ofNat 705881632,
    Int.negSucc 21348214, Int.negSucc 790257179, Int.ofNat 797372483, Int.negSucc 390914060, Int.negSucc 205488652, Int.ofNat 569141860, Int.negSucc 331796689, Int.ofNat 138740270,
    Int.ofNat 33249744, Int.negSucc 139224019, Int.negSucc 47513667, Int.negSucc 12492217, Int.ofNat 210316360, Int.negSucc 121160194, Int.ofNat 97605851, Int.negSucc 28147146,
    Int.negSucc 357946844, Int.ofNat 244856052, Int.ofNat 286939838, Int.negSucc 117171455, Int.negSucc 188548903, Int.negSucc 43108837, Int.ofNat 178363042, Int.negSucc 5368423,
    Int.negSucc 144317536, Int.ofNat 96517271, Int.ofNat 33126979, Int.negSucc 83473586, Int.ofNat 45541176, Int.ofNat 12453516, Int.negSucc 35640061, Int.ofNat 21087454,
    Int.ofNat 1051608, Int.negSucc 9944164, Int.ofNat 6884625, Int.negSucc 1498583, Int.negSucc 1090512, Int.ofNat 1208000, Int.negSucc 597003, Int.ofNat 161658,
    Int.ofNat 3253, Int.negSucc 35034, Int.ofNat 29071, Int.negSucc 18487, Int.ofNat 10260, Int.negSucc 5007, Int.ofNat 2134, Int.negSucc 793
],
  [
    Int.negSucc 1957306572589, Int.ofNat 3595763434020, Int.negSucc 2779929618944, Int.ofNat 1806931014325, Int.negSucc 1020280789053, Int.ofNat 588311627195, Int.negSucc 447512741410, Int.ofNat 391849287913,
    Int.negSucc 230307257949, Int.negSucc 93108017145, Int.ofNat 487846339250, Int.negSucc 798482097716, Int.ofNat 912242100882, Int.negSucc 818384921412, Int.ofNat 595485052723, Int.negSucc 351217960246,
    Int.ofNat 163438458300, Int.negSucc 56416672045, Int.ofNat 12659582154, Int.negSucc 1726450752, Int.ofNat 509442270, Int.ofNat 32365379, Int.negSucc 1001121569, Int.ofNat 1313368912,
    Int.negSucc 1006514849, Int.ofNat 723841797, Int.negSucc 334185717, Int.negSucc 56640099, Int.ofNat 711883407, Int.negSucc 950779905, Int.ofNat 583173167, Int.ofNat 43603643,
    Int.negSucc 636785437, Int.ofNat 470434566, Int.negSucc 47052020, Int.negSucc 300235509, Int.ofNat 387775535, Int.ofNat 37701921, Int.negSucc 258831586, Int.ofNat 236611977,
    Int.negSucc 132262521, Int.negSucc 221665529, Int.ofNat 252317479, Int.negSucc 17462768, Int.ofNat 15671917, Int.ofNat 103142425, Int.negSucc 204310588, Int.negSucc 96768629,
    Int.ofNat 42260501, Int.ofNat 196919282, Int.ofNat 222093181, Int.negSucc 310826196, Int.negSucc 216281937, Int.ofNat 319190545, Int.ofNat 2725655, Int.negSucc 185863406,
    Int.ofNat 117251048, Int.ofNat 14086840, Int.negSucc 74270626, Int.ofNat 59716338, Int.negSucc 5866356, Int.negSucc 32468136, Int.ofNat 28469513, Int.negSucc 4820091,
    Int.negSucc 9189833, Int.ofNat 8493089, Int.negSucc 2933343, Int.negSucc 462711, Int.ofNat 1182220, Int.negSucc 865146, Int.ofNat 467553, Int.negSucc 189986,
    Int.ofNat 22947, Int.ofNat 52543, Int.negSucc 64077, Int.ofNat 46685, Int.negSucc 25881, Int.ofNat 11736, Int.negSucc 4505, Int.ofNat 1494
],
  [
    Int.ofNat 182983419947, Int.negSucc 227326857081, Int.negSucc 138976043843, Int.ofNat 607580286646, Int.negSucc 1032123696037, Int.ofNat 1303566639143, Int.negSucc 1381399343131, Int.ofNat 1290271109404,
    Int.negSucc 1091130713982, Int.ofNat 849201681347, Int.negSucc 613612822336, Int.ofNat 412483320257, Int.negSucc 257546967239, Int.ofNat 149385716509, Int.negSucc 81924500763, Int.ofNat 44135175283,
    Int.negSucc 24499733560, Int.ofNat 13263079817, Int.negSucc 5793306004, Int.ofNat 613712618, Int.ofNat 1838715058, Int.negSucc 1957327046, Int.ofNat 997133791, Int.ofNat 45463780,
    Int.negSucc 404358841, Int.ofNat 721357869, Int.negSucc 856119148, Int.ofNat 1000689737, Int.negSucc 752473801, Int.ofNat 8567040, Int.ofNat 516264447, Int.negSucc 831455482,
    Int.ofNat 416393624, Int.ofNat 118383385, Int.negSucc 296522730, Int.ofNat 298996129, Int.ofNat 163946640, Int.negSucc 328424803, Int.ofNat 134290156, Int.negSucc 3130811,
    Int.negSucc 364867570, Int.ofNat 358537082, Int.ofNat 329040, Int.negSucc 53477638, Int.ofNat 266491721, Int.negSucc 396894372, Int.negSucc 32171575, Int.ofNat 129757285,
    Int.negSucc 90430869, Int.ofNat 476738184, Int.negSucc 184596452, Int.negSucc 522251625, Int.ofNat 395908290, Int.ofNat 118207465, Int.negSucc 252744739, Int.ofNat 118118053,
    Int.negSucc 2052792, Int.negSucc 61766535, Int.ofNat 86657946, Int.negSucc 39555380, Int.negSucc 28299641, Int.ofNat 44626239, Int.negSucc 17530440, Int.negSucc 6975297,
    Int.ofNat 11280024, Int.negSucc 5736256, Int.ofNat 1075840, Int.ofNat 684589, Int.negSucc 1019270, Int.ofNat 874615, Int.negSucc 530602, Int.ofNat 177247,
    Int.ofNat 40251, Int.negSucc 106331, Int.ofNat 88234, Int.negSucc 50682, Int.ofNat 22909, Int.negSucc 8550, Int.ofNat 2695, Int.negSucc 725
],
  [
    Int.ofNat 2090492554165, Int.negSucc 3849644382957, Int.ofNat 2967015945875, Int.negSucc 1817524404067, Int.ofNat 733914823022, Int.ofNat 35044470413, Int.negSucc 403032448310, Int.ofNat 439292860754,
    Int.negSucc 298597798810, Int.ofNat 131930336646, Int.negSucc 28589808452, Int.ofNat 3826458615, Int.negSucc 27117951681, Int.ofNat 57785133984, Int.negSucc 71841630867, Int.ofNat 65345525927,
    Int.negSucc 47480627006, Int.ofNat 28302640438, Int.negSucc 13714837715, Int.ofNat 4825855480, Int.negSucc 174335308, Int.negSucc 1485161691, Int.ofNat 1880164252, Int.negSucc 1413800477,
    Int.ofNat 1130439977, Int.negSucc 802639868, Int.ofNat 397029656, Int.ofNat 90371860, Int.negSucc 851881282, Int.ofNat 992198557, Int.negSucc 868430172, Int.ofNat 264082027,
    Int.ofNat 301348631, Int.negSucc 256467158, Int.ofNat 178689780, Int.ofNat 208751029, Int.negSucc 242847439, Int.negSucc 152801589, Int.ofNat 292078666, Int.negSucc 532982329,
    Int.ofNat 362292652, Int.ofNat 210268855, Int.negSucc 352217052, Int.ofNat 506219519, Int.negSucc 461322940, Int.negSucc 174826215, Int.ofNat 413026860, Int.negSucc 313713151,
    Int.ofNat 413837814, Int.ofNat 103223675, Int.negSucc 719781065, Int.ofNat 269552521, Int.ofNat 318032687, Int.negSucc 255118505, Int.ofNat 33575225, Int.negSucc 104568,
    Int.negSucc 28507073, Int.ofNat 102100713, Int.negSucc 72548178, Int.negSucc 27677776, Int.ofNat 65789574, Int.negSucc 30560132, Int.negSucc 8206442, Int.ofNat 17233478,
    Int.negSucc 9797424, Int.ofNat 2483516, Int.ofNat 898222, Int.negSucc 1921077, Int.ofNat 1743541, Int.negSucc 977208, Int.ofNat 221339, Int.ofNat 174613,
    Int.negSucc 237526, Int.ofNat 156118, Int.negSucc 69392, Int.ofNat 20799, Int.negSucc 2699, Int.negSucc 1325, Int.ofNat 1196, Int.negSucc 568
]
]

private def st_HH_ccc4_p6 : List (List Int) := [
  [
    Int.negSucc 4275905053857, Int.ofNat 7524587937030, Int.negSucc 4819143161264, Int.ofNat 1395170529777, Int.ofNat 1618555563756, Int.negSucc 3384648021900, Int.ofNat 3641250329261, Int.negSucc 2706862786741,
    Int.ofNat 1238170672448, Int.ofNat 101216504928, Int.negSucc 900339523090, Int.ofNat 1084377549833, Int.negSucc 835028423048, Int.ofNat 426301952860, Int.negSucc 78930211138, Int.negSucc 108701825692,
    Int.ofNat 148749525507, Int.negSucc 107209067071, Int.ofNat 49642486861, Int.negSucc 10826833728, Int.negSucc 3426621968, Int.ofNat 3629790110, Int.negSucc 249405855, Int.negSucc 1377965117,
    Int.ofNat 1147265631, Int.negSucc 820041184, Int.ofNat 675363677, Int.negSucc 936127935, Int.ofNat 556515929, Int.ofNat 126604722, Int.negSucc 711402097, Int.ofNat 1010240403,
    Int.negSucc 455009615, Int.negSucc 33712415, Int.ofNat 435532070, Int.negSucc 498106325, Int.negSucc 13010227, Int.ofNat 206906580, Int.negSucc 340054847, Int.ofNat 266413166,
    Int.ofNat 260484624, Int.negSucc 335594539, Int.ofNat 287023238, Int.negSucc 245820169, Int.negSucc 306880674, Int.ofNat 483042180, Int.negSucc 152303234, Int.ofNat 155208428,
    Int.ofNat 222094886, Int.negSucc 647361342, Int.ofNat 34805817, Int.ofNat 409047259, Int.negSucc 96240629, Int.negSucc 108553411, Int.negSucc 50460341, Int.ofNat 73989534,
    Int.ofNat 92538777, Int.negSucc 116191990, Int.negSucc 8103834, Int.ofNat 72954373, Int.negSucc 38797738, Int.negSucc 5401923, Int.ofNat 16333699, Int.negSucc 10438214,
    Int.ofNat 4622737, Int.negSucc 685489, Int.negSucc 2130676, Int.ofNat 2891343, Int.negSucc 1766812, Int.ofNat 281368, Int.ofNat 482716, Int.negSucc 517875,
    Int.ofNat 276529, Int.negSucc 75977, Int.negSucc 11036, Int.ofNat 26448, Int.negSucc 18068, Int.ofNat 8638, Int.negSucc 3306, Int.ofNat 1064
],
  [
    Int.ofNat 4122645217130, Int.negSucc 7105706062900, Int.ofNat 4154352457861, Int.negSucc 570993536310, Int.negSucc 2303212209582, Int.ofNat 3556311459755, Int.negSucc 3045282260939, Int.ofNat 1344451276016,
    Int.ofNat 622315319691, Int.negSucc 2040821851311, Int.ofNat 2523331630896, Int.negSucc 2160073685402, Int.ofNat 1345590109705, Int.negSucc 516319903881, Int.negSucc 46001909287, Int.ofNat 277328137367,
    Int.negSucc 269109451251, Int.ofNat 162632577025, Int.negSucc 62413033149, Int.ofNat 9202717114, Int.ofNat 4375339355, Int.negSucc 1346007527, Int.negSucc 2390543756, Int.ofNat 2043861171,
    Int.negSucc 454449753, Int.negSucc 602607307, Int.ofNat 469373504, Int.negSucc 257279190, Int.ofNat 515538385, Int.negSucc 485037997, Int.ofNat 374376162, Int.ofNat 364835438,
    Int.negSucc 825430852, Int.ofNat 643344012, Int.negSucc 264617712, Int.negSucc 574512216, Int.ofNat 807280172, Int.negSucc 548131089, Int.ofNat 237621241, Int.ofNat 511657979,
    Int.negSucc 663728640, Int.ofNat 402992233, Int.negSucc 270804152, Int.negSucc 352559391, Int.ofNat 573310202, Int.negSucc 144424380, Int.ofNat 135412178, Int.ofNat 151084032,
    Int.negSucc 486077577, Int.negSucc 63684431, Int.ofNat 277317219, Int.ofNat 136483963, Int.negSucc 155900551, Int.negSucc 223745564, Int.ofNat 218220945, Int.ofNat 116145114,
    Int.negSucc 206539906, Int.ofNat 36614438, Int.ofNat 76962338, Int.negSucc 58379634, Int.ofNat 14309043, Int.ofNat 4852203, Int.negSucc 12588039, Int.ofNat 14814491,
    Int.negSucc 8095312, Int.negSucc 1768790, Int.ofNat 6179114, Int.negSucc 4314955, Int.ofNat 784922, Int.ofNat 1083026, Int.negSucc 1138016, Int.ofNat 539481,
    Int.negSucc 80232, Int.negSucc 87914, Int.ofNat 91342, Int.negSucc 52663, Int.ofNat 22621, Int.negSucc 7810, Int.ofNat 2224, Int.negSucc 523
],
  [
    Int.negSucc 337957734932, Int.ofNat 511705208719, Int.negSucc 154289746686, Int.negSucc 77552851937, Int.negSucc 107187534787, Int.ofNat 777951939935, Int.negSucc 1720607538109, Int.ofNat 2549283054803,
    Int.negSucc 2910863869631, Int.ofNat 2665355195697, Int.negSucc 1934775967365, Int.ofNat 1016687421137, Int.negSucc 220728397421, Int.negSucc 265182292880, Int.ofNat 422982651776, Int.negSucc 357658281607,
    Int.ofNat 210088432933, Int.negSucc 83164023574, Int.ofNat 14995170991, Int.ofNat 4407844134, Int.negSucc 2577662912, Int.negSucc 1437696078, Int.ofNat 1085347643, Int.ofNat 886138442,
    Int.negSucc 1883226220, Int.ofNat 1432719903, Int.negSucc 404294751, Int.ofNat 91913970, Int.ofNat 289560871, Int.negSucc 491368831, Int.ofNat 886566524, Int.negSucc 1041371821,
    Int.ofNat 384951991, Int.ofNat 206361966, Int.negSucc 906457577, Int.ofNat 940980569, Int.negSucc 321220845, Int.negSucc 81997093, Int.ofNat 636781944, Int.negSucc 623820811,
    Int.ofNat 148148837, Int.negSucc 6228740, Int.negSucc 369692533, Int.ofNat 449898647, Int.negSucc 10020894, Int.ofNat 15537225, Int.ofNat 64454698, Int.negSucc 319659045,
    Int.ofNat 22638332, Int.ofNat 64154059, Int.ofNat 249398282, Int.negSucc 39423005, Int.negSucc 437057036, Int.ofNat 285471709, Int.ofNat 219477484, Int.negSucc 311264714,
    Int.ofNat 55186484, Int.ofNat 101263141, Int.negSucc 84097456, Int.ofNat 37777526, Int.negSucc 8235678, Int.negSucc 20617321, Int.ofNat 34217943, Int.negSucc 19464033,
    Int.negSucc 4381415, Int.ofNat 14390764, Int.negSucc 9361334, Int.ofNat 995429, Int.ofNat 2983374, Int.negSucc 2688999, Int.ofNat 1092162, Int.negSucc 19635,
    Int.negSucc 299670, Int.ofNat 245560, Int.negSucc 125377, Int.ofNat 47371, Int.negSucc 13558, Int.ofNat 2708, Int.negSucc 194, Int.negSucc 122
],
  [
    Int.negSucc 3808082242693, Int.ofNat 6608457358323, Int.negSucc 3918010194786, Int.ofNat 417645137413, Int.ofNat 2808963021183, Int.negSucc 4859218696519, Int.ofNat 5312827231351, Int.negSucc 4322616612897,
    Int.ofNat 2480086511875, Int.negSucc 530297879394, Int.negSucc 924366490868, Int.ofNat 1608722922586, Int.negSucc 1589482280011, Int.ofNat 1149382454896, Int.negSucc 610473969537, Int.ofNat 195059346857,
    Int.ofNat 20898475261, Int.negSucc 76265515308, Int.ofNat 52496031612, Int.negSucc 17165433013, Int.negSucc 1055281395, Int.ofNat 2853205069, Int.ofNat 603199116, Int.negSucc 1728694578,
    Int.ofNat 401490227, Int.ofNat 1468555392, Int.negSucc 1800745929, Int.ofNat 1355404080, Int.negSucc 800975766, Int.ofNat 318576944, Int.negSucc 27189286, Int.negSucc 802153607,
    Int.ofNat 1306936928, Int.negSucc 1355660719, Int.ofNat 859547157, Int.ofNat 256901550, Int.negSucc 839623720, Int.ofNat 1050977111, Int.negSucc 814889284, Int.ofNat 51321240,
    Int.ofNat 252904667, Int.negSucc 457145725, Int.ofNat 554711263, Int.negSucc 124702797, Int.ofNat 4475162, Int.negSucc 306644, Int.negSucc 345133028, Int.ofNat 220087256,
    Int.negSucc 33023938, Int.ofNat 196014789, Int.ofNat 131298972, Int.negSucc 542758967, Int.ofNat 223672474, Int.ofNat 344678948, Int.negSucc 344849335, Int.ofNat 8614710,
    Int.ofNat 127626201, Int.negSucc 76350668, Int.ofNat 40999553, Int.negSucc 24082295, Int.negSucc 20904611, Int.ofNat 51333060, Int.negSucc 30846154, Int.negSucc 8183423,
    Int.ofNat 23769441, Int.negSucc 13929363, Int.negSucc 260131, Int.ofNat 5915806, Int.negSucc 4368918, Int.ofNat 1285443, Int.ofNat 394346, Int.negSucc 677031,
    Int.ofNat 424068, Int.negSucc 171636, Int.ofNat 45599, Int.negSucc 4941, Int.negSucc 2320, Int.ofNat 1664, Int.negSucc 601, Int.ofNat 145
],
  [
    Int.ofNat 4928885356000, Int.negSucc 8527719385297, Int.ofNat 5069324319717, Int.negSucc 835012298981, Int.negSucc 2612014935517, Int.ofNat 4166556585781, Int.negSucc 3594723629798, Int.ofNat 1515913378892,
    Int.ofNat 984808789356, Int.negSucc 2889111341445, Int.ofNat 3646690665409, Int.negSucc 3290235965100, Int.ofNat 2264683271182, Int.negSucc 1124614715121, Int.ofNat 269299005867, Int.ofNat 164664730327,
    Int.negSucc 257864356252, Int.ofNat 179913577355, Int.negSucc 75241058952, Int.ofNat 12249015965, Int.ofNat 6240254744, Int.negSucc 3431726146, Int.negSucc 492867090, Int.ofNat 353918054,
    Int.ofNat 1582063657, Int.negSucc 2003274920, Int.ofNat 768947695, Int.ofNat 383414905, Int.negSucc 1098414906, Int.ofNat 995584888, Int.negSucc 1051552563, Int.ofNat 1015894335,
    Int.negSucc 512594837, Int.negSucc 53268836, Int.ofNat 926729417, Int.negSucc 1114019923, Int.ofNat 702878117, Int.negSucc 248841525, Int.negSucc 444363351, Int.ofNat 501670605,
    Int.negSucc 279038982, Int.ofNat 261713761, Int.ofNat 62540940, Int.negSucc 71611648, Int.negSucc 84387865, Int.negSucc 244877867, Int.ofNat 239076648, Int.negSucc 78044675,
    Int.ofNat 134726097, Int.ofNat 226558907, Int.negSucc 530554575, Int.ofNat 140978281, Int.ofNat 382086055, Int.negSucc 291387991, Int.negSucc 39606921, Int.ofNat 90280055,
    Int.negSucc 20040975, Int.ofNat 53253707, Int.negSucc 76060973, Int.negSucc 4185426, Int.ofNat 77112807, Int.negSucc 54627001, Int.negSucc 9328387, Int.ofNat 36275284,
    Int.negSucc 20254082, Int.negSucc 2253415, Int.ofNat 9743565, Int.negSucc 5859404, Int.ofNat 714942, Int.ofNat 1354628, Int.negSucc 1161019, Int.ofNat 460334,
    Int.negSucc 46435, Int.negSucc 64493, Int.ofNat 50597, Int.negSucc 21133, Int.ofNat 5269, Int.negSucc 207, Int.negSucc 560, Int.ofNat 352
],
  [
    Int.negSucc 2548577531567, Int.ofNat 4510091906704, Int.negSucc 3070052151545, Int.ofNat 1553485347493, Int.negSucc 751170384957, Int.ofNat 1031396947031, Int.negSucc 2164995456611, Int.ofNat 3488447533160,
    Int.negSucc 4289443342272, Int.ofNat 4171775371181, Int.negSucc 3207590823458, Int.ofNat 1823907133618, Int.negSucc 534955548606, Int.negSucc 309587070498, Int.ofNat 632279907710, Int.negSucc 574231132450,
    Int.ofNat 356350906550, Int.negSucc 151744010573, Int.ofNat 34159834427, Int.ofNat 5188646644, Int.negSucc 5813519467, Int.negSucc 33810934, Int.ofNat 1283738242, Int.ofNat 145297867,
    Int.negSucc 641217728, Int.negSucc 688773721, Int.ofNat 1733791775, Int.negSucc 1914669098, Int.ofNat 1174579264, Int.negSucc 410226878, Int.ofNat 23964800, Int.ofNat 550612395,
    Int.negSucc 884269728, Int.ofNat 1183706614, Int.negSucc 982955601, Int.ofNat 221019269, Int.ofNat 280047617, Int.negSucc 678111721, Int.ofNat 576977462, Int.negSucc 171949120,
    Int.ofNat 132150310, Int.negSucc 6491955, Int.negSucc 27088870, Int.negSucc 56752007, Int.negSucc 262778005, Int.ofNat 397224576, Int.negSucc 180151193, Int.ofNat 49395285,
    Int.ofNat 251110339, Int.negSucc 501436904, Int.ofNat 151745441, Int.ofNat 307085835, Int.negSucc 229463491, Int.ofNat 1317706, Int.negSucc 34477998, Int.ofNat 47210581,
    Int.ofNat 123594699, Int.negSucc 187989205, Int.ofNat 20641173, Int.ofNat 137329721, Int.negSucc 109705059, Int.negSucc 7602602, Int.ofNat 63671925, Int.negSucc 38680353,
    Int.negSucc 2553879, Int.ofNat 17633429, Int.negSucc 10993938, Int.ofNat 1274177, Int.ofNat 2783672, Int.negSucc 2390441, Int.ofNat 929049, Int.negSucc 38057,
    Int.negSucc 206817, Int.ofNat 167481, Int.negSucc 85209, Int.ofNat 33496, Int.negSucc 10953, Int.ofNat 3126, Int.negSucc 817, Int.ofNat 206
],
  [
    Int.negSucc 2994358850615, Int.ofNat 5101799433610, Int.negSucc 2725721487266, Int.negSucc 383458693651, Int.ofNat 3260499206481, Int.negSucc 5064390518717, Int.ofNat 5362309835394, Int.negSucc 4252373784863,
    Int.ofNat 2280181680996, Int.negSucc 187566063330, Int.negSucc 1386355723967, Int.ofNat 2122332558726, Int.negSucc 2067475047989, Int.ofNat 1523576801659, Int.negSucc 854566295730, Int.ofNat 325409024239,
    Int.negSucc 33521023451, Int.negSucc 59341167763, Int.ofNat 48564922161, Int.negSucc 15385914583, Int.negSucc 2900963134, Int.ofNat 4409165971, Int.negSucc 817660046, Int.negSucc 735639725,
    Int.negSucc 434871509, Int.ofNat 1369060275, Int.negSucc 915303521, Int.negSucc 118355020, Int.ofNat 900169061, Int.negSucc 777198695, Int.ofNat 618666100, Int.negSucc 447162410,
    Int.ofNat 260077751, Int.negSucc 80350315, Int.negSucc 410176344, Int.ofNat 492742815, Int.negSucc 299921605, Int.ofNat 42378666, Int.ofNat 307310030, Int.negSucc 109719697,
    Int.negSucc 173647919, Int.ofNat 211117889, Int.negSucc 223971789, Int.negSucc 174095302, Int.ofNat 518811131, Int.negSucc 295479182, Int.ofNat 55900872, Int.ofNat 267752777,
    Int.negSucc 564250964, Int.ofNat 241651251, Int.ofNat 217639148, Int.negSucc 255561194, Int.ofNat 143028084, Int.negSucc 173245427, Int.ofNat 50571907, Int.ofNat 259993576,
    Int.negSucc 315848370, Int.ofNat 15157396, Int.ofNat 235148233, Int.negSucc 177312746, Int.negSucc 18647598, Int.ofNat 108275614, Int.negSucc 63525488, Int.negSucc 6450762,
    Int.ofNat 31187914, Int.negSucc 18987506, Int.ofNat 1886093, Int.ofNat 5201800, Int.negSucc 4478520, Int.ofNat 1846965, Int.negSucc 179757, Int.negSucc 350707,
    Int.ofNat 342736, Int.negSucc 214018, Int.ofNat 111124, Int.negSucc 51875, Int.ofNat 22269, Int.negSucc 8779, Int.ofNat 3152, Int.negSucc 1023
],
  [
    Int.ofNat 4464502605775, Int.negSucc 7804423388197, Int.ofNat 4914106771422, Int.negSucc 1469460391170, Int.negSucc 1172477702439, Int.ofNat 2131134351678, Int.negSucc 1344112594421, Int.negSucc 511200880450,
    Int.ofNat 2433880112464, Int.negSucc 3596945891266, Int.ofNat 3673748475898, Int.negSucc 2862341571967, Int.ofNat 1664268759868, Int.negSucc 581185082321, Int.negSucc 99014187089, Int.ofNat 349655519989,
    Int.negSucc 315857801031, Int.ofNat 179157010175, Int.negSucc 62706718580, Int.ofNat 5839106884, Int.ofNat 6065789542, Int.negSucc 1878245730, Int.negSucc 1441056370, Int.ofNat 864660834,
    Int.ofNat 461742857, Int.negSucc 287126190, Int.negSucc 471754365, Int.ofNat 947374517, Int.negSucc 527013982, Int.negSucc 1478874, Int.ofNat 173768857, Int.negSucc 229200578,
    Int.ofNat 67920101, Int.negSucc 135213984, Int.ofNat 62781191, Int.ofNat 166813318, Int.negSucc 161227460, Int.ofNat 133521818, Int.ofNat 221720243, Int.negSucc 533038482,
    Int.ofNat 348035487, Int.negSucc 32558613, Int.negSucc 460542042, Int.ofNat 753143736, Int.negSucc 387344307, Int.negSucc 92945296, Int.ofNat 492984034, Int.negSucc 683922313,
    Int.ofNat 319322594, Int.ofNat 215263354, Int.negSucc 414515272, Int.ofNat 344277389, Int.negSucc 241499764, Int.negSucc 59470186, Int.ofNat 442717210, Int.negSucc 407584107,
    Int.negSucc 52639557, Int.ofNat 366251980, Int.negSucc 233566701, Int.negSucc 62248035, Int.ofNat 172997511, Int.negSucc 84056778, Int.negSucc 25750584, Int.ofNat 53974675,
    Int.negSucc 25614284, Int.negSucc 3308965, Int.ofNat 11471340, Int.negSucc 6931661, Int.ofNat 1357646, Int.ofNat 1022419, Int.negSucc 1106937, Int.ofNat 565798,
    Int.negSucc 175996, Int.ofNat 21723, Int.ofNat 11211, Int.negSucc 8893, Int.ofNat 3523, Int.negSucc 928, Int.ofNat 142, Int.ofNat 7
]
]

private def st_HH_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 90747809870, Int.negSucc 43968907235, Int.negSucc 363881088181, Int.ofNat 1006932951854, Int.negSucc 1778698364083, Int.ofNat 2488695614140, Int.negSucc 2910392100464, Int.ofNat 2876085022902,
    Int.negSucc 2364764932182, Int.ofNat 1524573957162, Int.negSucc 611732658399, Int.negSucc 122921969769, Int.ofNat 534315992300, Int.negSucc 621919740689, Int.ofNat 493685329670, Int.negSucc 291459522763,
    Int.ofNat 121352110581, Int.negSucc 25611580657, Int.negSucc 6497286955, Int.ofNat 6460974936, Int.negSucc 159046019, Int.negSucc 1907234343, Int.ofNat 655053915, Int.ofNat 728567518,
    Int.negSucc 656225689, Int.ofNat 174520699, Int.negSucc 46892004, Int.ofNat 307354588, Int.negSucc 517518896, Int.ofNat 186341131, Int.ofNat 211209138, Int.negSucc 589182355,
    Int.ofNat 687315090, Int.negSucc 527862552, Int.ofNat 363535497, Int.ofNat 80743626, Int.negSucc 525539796, Int.ofNat 837001322, Int.negSucc 890853546, Int.ofNat 336656345,
    Int.ofNat 371363265, Int.negSucc 879744818, Int.ofNat 1001381312, Int.negSucc 433558874, Int.negSucc 335574122, Int.ofNat 772582748, Int.negSucc 830709954, Int.ofNat 349559833,
    Int.ofNat 364056590, Int.negSucc 665396019, Int.ofNat 529774792, Int.negSucc 199759716, Int.negSucc 265074370, Int.ofNat 623394230, Int.negSucc 435242155, Int.negSucc 166269214,
    Int.ofNat 498808699, Int.negSucc 270296726, Int.negSucc 122296980, Int.ofNat 243554044, Int.negSucc 101705051, Int.negSucc 51327611, Int.ofNat 81037161, Int.negSucc 32428589,
    Int.negSucc 10729448, Int.ofNat 19728346, Int.negSucc 9943205, Int.ofNat 378671, Int.ofNat 2931977, Int.negSucc 2305163, Int.ofNat 912556, Int.negSucc 81271,
    Int.negSucc 171812, Int.ofNat 159691, Int.negSucc 92181, Int.ofNat 42179, Int.negSucc 16516, Int.ofNat 5740, Int.negSucc 1806, Int.ofNat 519
],
  [
    Int.negSucc 1370053060361, Int.ofNat 2322829789689, Int.negSucc 1240759892005, Int.negSucc 75617790382, Int.ofNat 1128271624442, Int.negSucc 1566826799643, Int.ofNat 1319770446085, Int.negSucc 590797566465,
    Int.negSucc 266880306914, Int.ofNat 920650124503, Int.negSucc 1190688087504, Int.ofNat 1086911193968, Int.negSucc 756026147997, Int.ofNat 381549733982, Int.negSucc 97600816463, Int.negSucc 48559963102,
    Int.ofNat 81877709550, Int.negSucc 57788383074, Int.ofNat 24327728654, Int.negSucc 4131486719, Int.negSucc 1363855474, Int.ofNat 225691356, Int.ofNat 1257630920, Int.negSucc 1097616980,
    Int.ofNat 266812103, Int.ofNat 150966269, Int.negSucc 295194341, Int.ofNat 361564100, Int.negSucc 740964991, Int.ofNat 1009030065, Int.negSucc 954444690, Int.ofNat 612191897,
    Int.ofNat 34367932, Int.negSucc 547482379, Int.ofNat 994585194, Int.negSucc 1189193431, Int.ofNat 926156772, Int.negSucc 400004979, Int.negSucc 456541715, Int.ofNat 1148752153,
    Int.negSucc 1258929302, Int.ofNat 863770628, Int.ofNat 40119894, Int.negSucc 893592120, Int.ofNat 1132328747, Int.negSucc 845269432, Int.ofNat 88328607, Int.ofNat 690087049,
    Int.negSucc 914322217, Int.ofNat 601372957, Int.negSucc 8486974, Int.negSucc 539369092, Int.ofNat 751092920, Int.negSucc 366464879, Int.negSucc 321998287, Int.ofNat 607141840,
    Int.negSucc 268166621, Int.negSucc 197968641, Int.ofNat 307588637, Int.negSucc 107769713, Int.negSucc 82392785, Int.ofNat 106715548, Int.negSucc 35642457, Int.negSucc 19914849,
    Int.ofNat 27294464, Int.negSucc 11496554, Int.negSucc 1317019, Int.ofNat 4610865, Int.negSucc 2910195, Int.ofNat 826152, Int.ofNat 148761, Int.negSucc 310452,
    Int.ofNat 201269, Int.negSucc 90096, Int.ofNat 31871, Int.negSucc 9535, Int.ofNat 2593, Int.negSucc 706, Int.ofNat 209, Int.negSucc 66
],
  [
    Int.ofNat 209762367492, Int.negSucc 392090374967, Int.ofNat 332026960423, Int.negSucc 291586079708, Int.ofNat 317808345362, Int.negSucc 420168267738, Int.ofNat 560535762946, Int.negSucc 672367066610,
    Int.ofNat 696239170338, Int.negSucc 610737178256, Int.ofNat 441241884835, Int.negSucc 243711917933, Int.ofNat 75741275627, Int.ofNat 28649698790, Int.negSucc 66997838090, Int.ofNat 60425569972,
    Int.negSucc 36257032164, Int.ofNat 14710618594, Int.negSucc 3198018907, Int.ofNat 46324095, Int.negSucc 311353201, Int.ofNat 588327769, Int.negSucc 97137559, Int.negSucc 722156992,
    Int.ofNat 1175005928, Int.negSucc 1382800404, Int.ofNat 1376367524, Int.negSucc 1281212291, Int.ofNat 976076070, Int.negSucc 326238560, Int.negSucc 413165865, Int.ofNat 1158744472,
    Int.negSucc 1561078770, Int.ofNat 1544756539, Int.negSucc 1139371404, Int.ofNat 302561358, Int.ofNat 606876592, Int.negSucc 1372665868, Int.ofNat 1658180365, Int.negSucc 1209261479,
    Int.ofNat 300386473, Int.ofNat 743802797, Int.negSucc 1419508845, Int.ofNat 1314224699, Int.negSucc 598130689, Int.negSucc 361409390, Int.ofNat 1065870883, Int.negSucc 1086688406,
    Int.ofNat 474568733, Int.ofNat 324374119, Int.negSucc 823905143, Int.ofNat 782073774, Int.negSucc 193449994, Int.negSucc 505591564, Int.ofNat 675802700, Int.negSucc 222678133,
    Int.negSucc 285809939, Int.ofNat 363340144, Int.negSucc 104319163, Int.negSucc 118197888, Int.ofNat 133821851, Int.negSucc 38245707, Int.negSucc 30852818, Int.ofNat 36388846,
    Int.negSucc 13498898, Int.negSucc 3391288, Int.ofNat 6797910, Int.negSucc 3762083, Int.ofNat 743580, Int.ofNat 458840, Int.negSucc 510969, Int.ofNat 266830,
    Int.negSucc 89844, Int.ofNat 17098, Int.ofNat 1258, Int.negSucc 2532, Int.ofNat 1174, Int.negSucc 352, Int.ofNat 71, Int.negSucc 6
],
  [
    Int.negSucc 173960930201, Int.ofNat 345430641171, Int.negSucc 338965884682, Int.ofNat 330589172735, Int.negSucc 319834494708, Int.ofNat 302496489174, Int.negSucc 271774663922, Int.ofNat 223336945382,
    Int.negSucc 159096454969, Int.ofNat 88749732976, Int.negSucc 25694314547, Int.negSucc 18390790375, Int.ofNat 39045869432, Int.negSucc 39623017095, Int.ofNat 28828078190, Int.negSucc 15620357525,
    Int.ofNat 5767136681, Int.negSucc 759976312, Int.negSucc 848914149, Int.ofNat 1038406618, Int.negSucc 1216481636, Int.ofNat 1497991732, Int.negSucc 1761569909, Int.ofNat 1682966994,
    Int.negSucc 1329433757, Int.ofNat 800406687, Int.negSucc 119772412, Int.negSucc 555963102, Int.ofNat 1265777057, Int.negSucc 1723519491, Int.ofNat 1846075989, Int.negSucc 1538559207,
    Int.ofNat 787028691, Int.ofNat 126313958, Int.negSucc 1079150088, Int.ofNat 1709594968, Int.negSucc 1791172643, Int.ofNat 1312804131, Int.negSucc 293121256, Int.negSucc 801140123,
    Int.ofNat 1539222384, Int.negSucc 1641167771, Int.ofNat 963375516, Int.ofNat 95477188, Int.negSucc 1002633753, Int.ofNat 1377441077, Int.negSucc 975111542, Int.ofNat 90048254,
    Int.ofNat 714984169, Int.negSucc 1019176784, Int.ofNat 666065754, Int.ofNat 73430050, Int.negSucc 682592491, Int.ofNat 677533585, Int.negSucc 125164302, Int.negSucc 378316915,
    Int.ofNat 398494596, Int.negSucc 85199527, Int.negSucc 157107509, Int.ofNat 158410411, Int.negSucc 38375714, Int.negSucc 43223193, Int.ofNat 46218636, Int.negSucc 15614110,
    Int.negSucc 5810253, Int.ofNat 9400562, Int.negSucc 4828652, Int.ofNat 669881, Int.ofNat 842275, Int.negSucc 773483, Int.ofNat 358885, Int.negSucc 92909,
    Int.negSucc 1940, Int.ofNat 16167, Int.negSucc 9930, Int.ofNat 3997, Int.negSucc 1228, Int.ofNat 296, Int.negSucc 54, Int.ofNat 5
],
  [
    Int.ofNat 46148404572, Int.negSucc 90406713132, Int.ofNat 84924643100, Int.negSucc 75918783134, Int.ofNat 63675640632, Int.negSucc 48409931181, Int.ofNat 31015728125, Int.negSucc 13053360641,
    Int.negSucc 3006807931, Int.ofNat 14718967897, Int.negSucc 20455355433, Int.ofNat 20274097532, Int.negSucc 15872358939, Int.ofNat 9743404308, Int.negSucc 4233464689, Int.ofNat 487011405,
    Int.ofNat 1312397422, Int.negSucc 1915245894, Int.ofNat 1902934429, Int.negSucc 1792331285, Int.ofNat 1559699611, Int.negSucc 1190658759, Int.ofNat 640200926, Int.ofNat 68055505,
    Int.negSucc 743650697, Int.ofNat 1391326348, Int.negSucc 1792270689, Int.ofNat 1962184936, Int.negSucc 1764610830, Int.ofNat 1189835421, Int.negSucc 377444174, Int.negSucc 603624091,
    Int.ofNat 1398681061, Int.negSucc 1873091561, Int.ofNat 1837159120, Int.negSucc 1219085142, Int.ofNat 275472973, Int.ofNat 814188588, Int.negSucc 1578910057, Int.ofNat 1718733731,
    Int.negSucc 1226807430, Int.ofNat 196230831, Int.ofNat 835762322, Int.negSucc 1404801015, Int.ofNat 1318984904, Int.negSucc 540640870, Int.negSucc 414030820, Int.ofNat 1034132669,
    Int.negSucc 1032329793, Int.ofNat 390355873, Int.ofNat 386052901, Int.negSucc 803776783, Int.ofNat 593372554, Int.ofNat 18916186, Int.negSucc 461612109, Int.ofNat 401807138,
    Int.negSucc 46793273, Int.negSucc 196220332, Int.ofNat 176119370, Int.negSucc 34041577, Int.negSucc 56584952, Int.ofNat 55724527, Int.negSucc 17319425, Int.negSucc 8563609,
    Int.ofNat 12266422, Int.negSucc 6026520, Int.ofNat 594247, Int.ofNat 1288098, Int.negSucc 1091090, Int.ofNat 476370, Int.negSucc 99992, Int.negSucc 24837,
    Int.ofNat 35216, Int.negSucc 19747, Int.ofNat 7871, Int.negSucc 2471, Int.ofNat 627, Int.negSucc 126, Int.ofNat 18, Int.negSucc 1
],
  [
    Int.negSucc 2343530774, Int.ofNat 4202234248, Int.negSucc 2856276989, Int.ofNat 758916863, Int.ofNat 1768535272, Int.negSucc 4426268902, Int.ofNat 6712491419, Int.negSucc 8248327644,
    Int.ofNat 8615172691, Int.negSucc 7799561486, Int.ofNat 5945164575, Int.negSucc 3644059628, Int.ofNat 1401541877, Int.ofNat 232057732, Int.negSucc 1145847645, Int.ofNat 1355936342,
    Int.negSucc 1140504278, Int.ofNat 699813192, Int.negSucc 172503013, Int.negSucc 361111650, Int.ofNat 925997150, Int.negSucc 1404653121, Int.ofNat 1807189005, Int.negSucc 1974785994,
    Int.ofNat 1919383929, Int.negSucc 1579267164, Int.ofNat 978632934, Int.negSucc 216932683, Int.negSucc 651471947, Int.ofNat 1384661120, Int.negSucc 1881753731, Int.ofNat 1955302228,
    Int.negSucc 1553957890, Int.ofNat 780475434, Int.ofNat 247724306, Int.negSucc 1176308670, Int.ofNat 1756179483, Int.negSucc 1771256854, Int.ofNat 1149580784, Int.negSucc 158278704,
    Int.negSucc 876660755, Int.ofNat 1519820426, Int.negSucc 1472320854, Int.ofNat 812974727, Int.ofNat 172344012, Int.negSucc 988434336, Int.ofNat 1213496814, Int.negSucc 796265653,
    Int.ofNat 4781688, Int.ofNat 666994648, Int.negSucc 821459118, Int.ofNat 422160091, Int.ofNat 188097214, Int.negSucc 517300212, Int.ofNat 365951645, Int.ofNat 9983077,
    Int.negSucc 231053794, Int.ofNat 182883154, Int.negSucc 23753664, Int.negSucc 70238482, Int.ofNat 63698062, Int.negSucc 18003528, Int.negSucc 11645034, Int.ofNat 15193610,
    Int.negSucc 7227150, Int.ofNat 489469, Int.ofNat 1782276, Int.negSucc 1449729, Int.ofNat 613991, Int.negSucc 110594, Int.negSucc 51075, Int.ofNat 58116,
    Int.negSucc 31942, Int.ofNat 12828, Int.negSucc 4110, Int.ofNat 1077, Int.negSucc 229, Int.ofNat 37, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 1436442505, Int.ofNat 2865432742, Int.negSucc 2953547893, Int.ofNat 2976227895, Int.negSucc 2999372233, Int.ofNat 2847052765, Int.negSucc 2584616726, Int.ofNat 2094792623,
    Int.negSucc 1506605230, Int.ofNat 826839940, Int.negSucc 239325901, Int.negSucc 183078046, Int.ofNat 347977241, Int.negSucc 242773985, Int.negSucc 43661202, Int.ofNat 488857712,
    Int.negSucc 919813901, Int.ofNat 1381253645, Int.negSucc 1703731045, Int.ofNat 1969567291, Int.negSucc 2027348051, Int.ofNat 1924114869, Int.negSucc 1597911964, Int.ofNat 1053109698,
    Int.negSucc 393066786, Int.negSucc 400688842, Int.ofNat 1091076628, Int.negSucc 1675678338, Int.ofNat 1939063208, Int.negSucc 1835452506, Int.ofNat 1384017277, Int.negSucc 562736089,
    Int.negSucc 325978552, Int.ofNat 1182849071, Int.negSucc 1702451839, Int.ofNat 1698164115, Int.negSucc 1249505004, Int.ofNat 330697750, Int.ofNat 620446020, Int.negSucc 1314133145,
    Int.ofNat 1538927786, Int.negSucc 1060723149, Int.ofNat 234690845, Int.ofNat 628029523, Int.negSucc 1197648325, Int.ofNat 1035094920, Int.negSucc 433650336, Int.negSucc 315739492,
    Int.ofNat 843483247, Int.negSucc 709967769, Int.ofNat 186613583, Int.ofNat 348511871, Int.negSucc 527419415, Int.ofNat 290362953, Int.ofNat 78793619, Int.negSucc 255887406,
    Int.ofNat 175762401, Int.negSucc 7123220, Int.negSucc 83114290, Int.ofNat 68935929, Int.negSucc 17104949, Int.negSucc 15014271, Int.ofNat 17944944, Int.negSucc 8272531,
    Int.ofNat 316625, Int.ofNat 2308236, Int.negSucc 1828916, Int.ofNat 762234, Int.negSucc 122819, Int.negSucc 80125, Int.ofNat 84259, Int.negSucc 46245,
    Int.ofNat 18798, Int.negSucc 6137, Int.ofNat 1649, Int.negSucc 363, Int.ofNat 62, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 936696661, Int.negSucc 1851347573, Int.ofNat 1828434321, Int.negSucc 1758226506, Int.ofNat 1686671208, Int.negSucc 1567271618, Int.ofNat 1460268457, Int.negSucc 1324365953,
    Int.ofNat 1237810545, Int.negSucc 1157436299, Int.ofNat 1160508926, Int.negSucc 1181110679, Int.ofNat 1268491083, Int.negSucc 1333885878, Int.ofNat 1399090807, Int.negSucc 1389954223,
    Int.ofNat 1315439399, Int.negSucc 1148794722, Int.ofNat 882480055, Int.negSucc 545869339, Int.ofNat 117021427, Int.ofNat 318545372, Int.negSucc 772276437, Int.ofNat 1130087313,
    Int.negSucc 1374084757, Int.ofNat 1428320443, Int.negSucc 1256919299, Int.ofNat 890922899, Int.negSucc 326706829, Int.negSucc 288307110, Int.ofNat 875788142, Int.negSucc 1274525007,
    Int.ofNat 1365109355, Int.negSucc 1136479699, Int.ofNat 576365858, Int.ofNat 126471237, Int.negSucc 786700815, Int.ofNat 1202168062, Int.negSucc 1178506477, Int.ofNat 761654120,
    Int.negSucc 70955551, Int.negSucc 631063255, Int.ofNat 1014233357, Int.negSucc 962604985, Int.ofNat 489817905, Int.ofNat 188546135, Int.negSucc 683782068, Int.ofNat 786355068,
    Int.negSucc 472876556, Int.negSucc 68513416, Int.ofNat 462875497, Int.negSucc 481002084, Int.ofNat 182996693, Int.ofNat 148632250, Int.negSucc 264892136, Int.ofNat 153754082,
    Int.ofNat 14758495, Int.negSucc 93776511, Int.ofNat 70423077, Int.negSucc 14260286, Int.negSucc 18554801, Int.ofNat 20266289, Int.negSucc 8998471, Int.ofNat 34470,
    Int.ofNat 2846525, Int.negSucc 2203251, Int.ofNat 908118, Int.negSucc 133482, Int.negSucc 111489, Int.ofNat 112739, Int.negSucc 62156, Int.ofNat 25599,
    Int.negSucc 8504, Int.ofNat 2335, Int.negSucc 528, Int.ofNat 95, Int.negSucc 12, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc4_p8 : List (List Int) := [
  [
    Int.negSucc 1048679392, Int.ofNat 2122391999, Int.negSucc 2082335149, Int.ofNat 2091413497, Int.negSucc 2036951283, Int.ofNat 2028522149, Int.negSucc 1960222032, Int.ofNat 1930022012,
    Int.negSucc 1843908893, Int.ofNat 1776278404, Int.negSucc 1652895098, Int.ofNat 1511660016, Int.negSucc 1313689705, Int.ofNat 1054530046, Int.negSucc 751835168, Int.ofNat 361845743,
    Int.ofNat 30173929, Int.negSucc 495655954, Int.ofNat 895382763, Int.negSucc 1302271478, Int.ofNat 1567257074, Int.negSucc 1729040604, Int.ofNat 1700993741, Int.negSucc 1467728021,
    Int.ofNat 1074826411, Int.negSucc 474393218, Int.negSucc 150973492, Int.ofNat 818718081, Int.negSucc 1317488035, Int.ofNat 1583849641, Int.negSucc 1559971373, Int.ofNat 1149297627,
    Int.negSucc 540208957, Int.negSucc 248829181, Int.ofNat 944072268, Int.negSucc 1340592395, Int.ofNat 1399214710, Int.negSucc 941929932, Int.ofNat 248811372, Int.ofNat 508927936,
    Int.negSucc 1095063625, Int.ofNat 1143504002, Int.negSucc 797901575, Int.ofNat 141341316, Int.ofNat 578074801, Int.negSucc 836284765, Int.ofNat 729661955, Int.negSucc 268082881,
    Int.negSucc 313142872, Int.ofNat 502336699, Int.negSucc 379602110, Int.ofNat 59903629, Int.ofNat 206245955, Int.negSucc 253807738, Int.ofNat 118359545, Int.ofNat 39313450,
    Int.negSucc 100596661, Int.ofNat 67525245, Int.negSucc 9425646, Int.negSucc 22045538, Int.ofNat 21910213, Int.negSucc 9261882, Int.negSucc 388515, Int.ofNat 3373938,
    Int.negSucc 2544599, Int.ofNat 1036656, Int.negSucc 138551, Int.negSucc 144687, Int.ofNat 142392, Int.negSucc 78956, Int.ofNat 32932, Int.negSucc 11117,
    Int.ofNat 3111, Int.negSucc 721, Int.ofNat 134, Int.negSucc 18, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 466769146, Int.negSucc 944493020, Int.ofNat 908315553, Int.negSucc 894035144, Int.ofNat 831084741, Int.negSucc 789631459, Int.ofNat 696837956, Int.negSucc 623765114,
    Int.ofNat 496760771, Int.negSucc 385537804, Int.ofNat 221222033, Int.negSucc 67915335, Int.negSucc 127590274, Int.ofNat 313418386, Int.negSucc 513257967, Int.ofNat 696910749,
    Int.negSucc 848059024, Int.ofNat 967965840, Int.negSucc 1001639243, Int.ofNat 985716318, Int.negSucc 848331870, Int.ofNat 653354775, Int.negSucc 354778654, Int.ofNat 20538815,
    Int.ofNat 326780304, Int.negSucc 647717097, Int.ofNat 849476746, Int.negSucc 944738391, Int.ofNat 840514879, Int.negSucc 595172123, Int.ofNat 222362039, Int.ofNat 213363768,
    Int.negSucc 565840518, Int.ofNat 807324680, Int.negSucc 805599195, Int.ofNat 579573664, Int.negSucc 209061925, Int.negSucc 258169610, Int.ofNat 583662169, Int.negSucc 709800841,
    Int.ofNat 584880140, Int.negSucc 193734589, Int.negSucc 208418367, Int.ofNat 511925134, Int.negSucc 591720882, Int.ofNat 321438658, Int.ofNat 30732383, Int.negSucc 336141898,
    Int.ofNat 454666551, Int.negSucc 239108871, Int.negSucc 57884583, Int.ofNat 239658584, Int.negSucc 221605449, Int.ofNat 73663735, Int.ofNat 62900777, Int.negSucc 102087422,
    Int.ofNat 60155406, Int.negSucc 2936908, Int.negSucc 25162857, Int.ofNat 22665305, Int.negSucc 8967347, Int.negSucc 962449, Int.ofNat 3862821, Int.negSucc 2824755,
    Int.ofNat 1132821, Int.negSucc 133864, Int.negSucc 179171, Int.ofNat 171866, Int.negSucc 95758, Int.ofNat 40403, Int.negSucc 13842, Int.ofNat 3942,
    Int.negSucc 933, Int.ofNat 178, Int.negSucc 25, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 357018473, Int.negSucc 737173442, Int.ofNat 735080006, Int.negSucc 777579302, Int.ofNat 793508908, Int.negSucc 848596978, Int.ofNat 874694966, Int.negSucc 929684501,
    Int.ofNat 952715519, Int.negSucc 988182066, Int.ofNat 989078007, Int.negSucc 979233900, Int.ofNat 934280330, Int.negSucc 851212137, Int.ofNat 737822320, Int.negSucc 562902431,
    Int.ofNat 372376840, Int.negSucc 115022997, Int.negSucc 129773836, Int.ofNat 413240997, Int.negSucc 644644017, Int.ofNat 848483022, Int.negSucc 962266740, Int.ofNat 966515183,
    Int.negSucc 868956942, Int.ofNat 619675358, Int.negSucc 308929482, Int.negSucc 93819888, Int.ofNat 463656650, Int.negSucc 761229718, Int.ofNat 924476324, Int.negSucc 861697626,
    Int.ofNat 642828546, Int.negSucc 234781694, Int.negSucc 215351123, Int.ofNat 588179300, Int.negSucc 821255283, Int.ofNat 746937481, Int.negSucc 472310951, Int.ofNat 37504897,
    Int.ofNat 417371345, Int.negSucc 639568230, Int.ofNat 641237365, Int.negSucc 373377377, Int.negSucc 61626565, Int.ofNat 348015172, Int.negSucc 485928313, Int.ofNat 362243925,
    Int.negSucc 51590845, Int.negSucc 149590673, Int.ofNat 241708392, Int.negSucc 171454822, Int.ofNat 25765421, Int.ofNat 81600270, Int.negSucc 97312752, Int.ofNat 48867114,
    Int.ofNat 4513972, Int.negSucc 27520524, Int.ofNat 22388863, Int.negSucc 8087849, Int.negSucc 1668030, Int.ofNat 4281480, Int.negSucc 3018404, Int.ofNat 1183730,
    Int.negSucc 115990, Int.negSucc 214199, Int.ofNat 199695, Int.negSucc 111579, Int.ofNat 47554, Int.negSucc 16511, Int.ofNat 4777, Int.negSucc 1152,
    Int.ofNat 226, Int.negSucc 33, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 470552966, Int.ofNat 961834734, Int.negSucc 941465107, Int.ofNat 961334349, Int.negSucc 937248455, Int.ofNat 949486567, Int.negSucc 912842651, Int.ofNat 905282424,
    Int.negSucc 843689058, Int.ofNat 800111182, Int.negSucc 700446975, Int.ofNat 604471482, Int.negSucc 458424044, Int.ofNat 301370431, Int.negSucc 114038402, Int.negSucc 93364076,
    Int.ofNat 294049600, Int.negSucc 510233984, Int.ofNat 669675055, Int.negSucc 820860083, Int.ofNat 869230069, Int.negSucc 871143511, Int.ofNat 757132443, Int.negSucc 565885426,
    Int.ofNat 305294681, Int.ofNat 21269043, Int.negSucc 314374290, Int.ofNat 598448989, Int.negSucc 745754129, Int.ofNat 776504074, Int.negSucc 654231626, Int.ofNat 372388082,
    Int.negSucc 49286808, Int.negSucc 320639714, Int.ofNat 573620460, Int.negSucc 661773959, Int.ofNat 588762436, Int.negSucc 284775636, Int.negSucc 49886788, Int.ofNat 371719269,
    Int.negSucc 565050252, Int.ofNat 474192158, Int.negSucc 257787248, Int.negSucc 66567122, Int.ofNat 364531219, Int.negSucc 375056328, Int.ofNat 267465745, Int.negSucc 27860851,
    Int.negSucc 220535049, Int.ofNat 212355609, Int.negSucc 110489126, Int.negSucc 18407044, Int.ofNat 92157407, Int.negSucc 86240655, Int.ofNat 34831024, Int.ofNat 11989779,
    Int.negSucc 28742278, Int.ofNat 21037363, Int.negSucc 6675014, Int.negSucc 2454806, Int.ofNat 4596317, Int.negSucc 3106095, Int.ofNat 1180663, Int.negSucc 83041,
    Int.negSucc 248718, Int.ofNat 224397, Int.negSucc 125427, Int.ofNat 53906, Int.negSucc 18944, Int.ofNat 5561, Int.negSucc 1364, Int.ofNat 273,
    Int.negSucc 41, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26001176, Int.negSucc 45762595, Int.ofNat 41523542, Int.negSucc 25003522, Int.ofNat 9818489, Int.ofNat 16843236, Int.negSucc 43276208, Int.ofNat 79173906,
    Int.negSucc 115903326, Int.ofNat 157994127, Int.negSucc 201167092, Int.ofNat 242657326, Int.negSucc 283759136, Int.ofNat 313053229, Int.negSucc 338174664, Int.ofNat 339913136,
    Int.negSucc 331988942, Int.ofNat 292071307, Int.negSucc 238069790, Int.ofNat 153408579, Int.negSucc 56278381, Int.negSucc 53818525, Int.ofNat 164011470, Int.negSucc 253954970,
    Int.ofNat 321892202, Int.negSucc 335873217, Int.ofNat 308312999, Int.negSucc 220091449, Int.ofNat 94445311, Int.ofNat 51122654, Int.negSucc 194244350, Int.ofNat 286535829,
    Int.negSucc 322584002, Int.ofNat 270182383, Int.negSucc 149280681, Int.negSucc 8501276, Int.ofNat 170781072, Int.negSucc 265336145, Int.ofNat 279534180, Int.negSucc 194302546,
    Int.ofNat 38117413, Int.ofNat 117119096, Int.negSucc 226997688, Int.ofNat 236519922, Int.negSucc 141918699, Int.ofNat 5706712, Int.ofNat 127712054, Int.negSucc 182051135,
    Int.ofNat 139005649, Int.negSucc 48289596, Int.negSucc 52624632, Int.ofNat 92816054, Int.negSucc 69903363, Int.ofNat 19674333, Int.ofNat 18485638, Int.negSucc 28549434,
    Int.ofNat 18686653, Int.negSucc 4855839, Int.negSucc 3246828, Int.ofNat 4775825, Int.negSucc 3076865, Int.ofNat 1120556, Int.negSucc 35255, Int.negSucc 281301,
    Int.ofNat 244577, Int.negSucc 136400, Int.ofNat 59015, Int.negSucc 20962, Int.ofNat 6235, Int.negSucc 1553, Int.ofNat 317, Int.negSucc 49,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 270568244, Int.negSucc 559228865, Int.ofNat 547125504, Int.negSucc 570490042, Int.ofNat 562109644, Int.negSucc 586727995, Int.ofNat 576898756, Int.negSucc 594998824,
    Int.ofNat 575769641, Int.negSucc 575796022, Int.ofNat 537264562, Int.negSucc 505297898, Int.ofNat 438032810, Int.negSucc 361942268, Int.ofNat 261718217, Int.negSucc 138807316,
    Int.ofNat 13291339, Int.ofNat 139910259, Int.negSucc 265226023, Int.ofNat 406378316, Int.negSucc 488712685, Int.ofNat 555878574, Int.negSucc 549036941, Int.ofNat 488653120,
    Int.negSucc 372119579, Int.ofNat 185059973, Int.ofNat 3694744, Int.negSucc 227340152, Int.ofNat 386374029, Int.negSucc 493673859, Int.ofNat 506235204, Int.negSucc 394185132,
    Int.ofNat 227965671, Int.ofNat 25586083, Int.negSucc 245819199, Int.ofNat 395419398, Int.negSucc 455014631, Int.ofNat 330689788, Int.negSucc 148057704, Int.negSucc 96342572,
    Int.ofNat 308821174, Int.negSucc 347783097, Int.ofNat 296674109, Int.negSucc 112119233, Int.negSucc 122907211, Int.ofNat 204014030, Int.negSucc 233772904, Int.ofNat 132465860,
    Int.ofNat 36625775, Int.negSucc 72791598, Int.ofNat 83778191, Int.negSucc 50282816, Int.ofNat 5201873, Int.ofNat 23132570, Int.negSucc 26838360, Int.ofNat 15533976,
    Int.negSucc 2815366, Int.negSucc 3954902, Int.ofNat 4795805, Int.negSucc 2930086, Int.ofNat 1006687, Int.ofNat 24799, Int.negSucc 310187, Int.ofNat 259040,
    Int.negSucc 143777, Int.ofNat 62517, Int.negSucc 22416, Int.ofNat 6749, Int.negSucc 1705, Int.ofNat 354, Int.negSucc 56, Int.ofNat 5,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 175845641, Int.ofNat 358565803, Int.negSucc 350153457, Int.ofNat 355179331, Int.negSucc 343624769, Int.ofNat 344501156, Int.negSucc 326529003, Int.ofNat 319112010,
    Int.negSucc 290376042, Int.ofNat 269343387, Int.negSucc 225732505, Int.ofNat 186219849, Int.negSucc 126180116, Int.ofNat 66731948, Int.ofNat 5535375, Int.negSucc 79016691,
    Int.ofNat 150652190, Int.negSucc 221668985, Int.ofNat 271121733, Int.negSucc 313509696, Int.ofNat 316662695, Int.negSucc 303690256, Int.ofNat 247481749, Int.negSucc 169838074,
    Int.ofNat 68556190, Int.ofNat 46840741, Int.negSucc 145657582, Int.ofNat 234545475, Int.negSucc 269546885, Int.ofNat 264816668, Int.negSucc 205433962, Int.ofNat 98889812,
    Int.ofNat 15270068, Int.negSucc 137421125, Int.ofNat 210116279, Int.negSucc 225298957, Int.ofNat 185201034, Int.negSucc 71733282, Int.negSucc 40925906, Int.ofNat 143265788,
    Int.negSucc 195086057, Int.ofNat 148302838, Int.negSucc 68625422, Int.negSucc 42563928, Int.ofNat 135836250, Int.negSucc 122534938, Int.ofNat 79543081, Int.ofNat 4392439,
    Int.negSucc 84141558, Int.ofNat 67138663, Int.negSucc 29930028, Int.negSucc 6941358, Int.ofNat 25375723, Int.negSucc 23723447, Int.ofNat 11877249, Int.negSucc 767935,
    Int.negSucc 4492805, Int.ofNat 4644626, Int.negSucc 2676115, Int.ofNat 848374, Int.ofNat 92477, Int.negSucc 333435, Int.ofNat 266901, Int.negSucc 147095,
    Int.ofNat 64174, Int.negSucc 23199, Int.ofNat 7062, Int.negSucc 1808, Int.ofNat 381, Int.negSucc 61, Int.ofNat 5, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 44991029, Int.ofNat 97261972, Int.negSucc 93634757, Int.ofNat 104419508, Int.negSucc 104088199, Int.ofNat 117577543, Int.negSucc 119627217, Int.ofNat 134043316,
    Int.negSucc 136796874, Int.ofNat 149007888, Int.negSucc 149811837, Int.ofNat 155193477, Int.negSucc 150460912, Int.ofNat 143482292, Int.negSucc 129385927, Int.ofNat 105487526,
    Int.negSucc 79675713, Int.ofNat 38654527, Int.negSucc 2944944, Int.negSucc 47098183, Int.ofNat 84125918, Int.negSucc 125155150, Int.ofNat 148172693, Int.negSucc 157238298,
    Int.ofNat 149904631, Int.negSucc 113262670, Int.ofNat 70402500, Int.negSucc 1224529, Int.negSucc 58665483, Int.ofNat 115785093, Int.negSucc 151783081, Int.ofNat 147573272,
    Int.negSucc 123606221, Int.ofNat 54602097, Int.ofNat 18277466, Int.negSucc 86583652, Int.ofNat 139015642, Int.negSucc 130113075, Int.ofNat 97812883, Int.negSucc 23626265,
    Int.negSucc 59062353, Int.ofNat 99498332, Int.negSucc 118216235, Int.ofNat 80428701, Int.negSucc 8124599, Int.negSucc 33066877, Int.ofNat 75096182, Int.negSucc 69072422,
    Int.ofNat 26864060, Int.negSucc 11420492, Int.negSucc 15580680, Int.ofNat 25080673, Int.negSucc 19530372, Int.ofNat 8072945, Int.ofNat 1077534, Int.negSucc 4793695,
    Int.ofNat 4327038, Int.negSucc 2335465, Int.ofNat 659729, Int.ofNat 161711, Int.negSucc 349170, Int.ofNat 267683, Int.negSucc 146194, Int.ofNat 63898,
    Int.negSucc 23261, Int.ofNat 7153, Int.negSucc 1854, Int.ofNat 396, Int.negSucc 65, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 130855413, Int.negSucc 271459307, Int.ofNat 263344134, Int.negSucc 274490149, Int.ofNat 266816254, Int.negSucc 277539177, Int.ofNat 267802944, Int.negSucc 274542302,
    Int.ofNat 259145446, Int.negSucc 256699930, Int.ofNat 231558214, Int.negSucc 213895644, Int.ofNat 175787459, Int.negSucc 138102879, Int.ofNat 86929225, Int.negSucc 29183330,
    Int.negSucc 29284133, Int.ofNat 98132493, Int.negSucc 150490973, Int.ofNat 210133895, Int.negSucc 237103608, Int.ofNat 259686665, Int.negSucc 243723086, Int.ofNat 207347517,
    Int.negSucc 145448109, Int.ofNat 54791899, Int.ofNat 30191567, Int.negSucc 130189371, Int.ofNat 191800509, Int.negSucc 231323635, Int.ofNat 224443991, Int.negSucc 162332169,
    Int.ofNat 82929806, Int.ofNat 36005412, Int.negSucc 128582339, Int.ofNat 187630830, Int.negSucc 205243447, Int.ofNat 135115570, Int.negSucc 51335888, Int.negSucc 60684446,
    Int.ofNat 150795381, Int.negSucc 153664540, Int.ofNat 126490555, Int.negSucc 37328890, Int.negSucc 67359106, Int.ofNat 86857786, Int.negSucc 97879273, Int.ofNat 48971332,
    Int.ofNat 24275848, Int.negSucc 20211865, Int.ofNat 22540629, Int.negSucc 14739167, Int.ofNat 4480327, Int.ofNat 2551021, Int.negSucc 4822786, Int.ofNat 3865309,
    Int.negSucc 1936468, Int.ofNat 457668, Int.ofNat 225950, Int.negSucc 355889, Int.ofNat 261383, Int.negSucc 141236, Int.ofNat 61758, Int.negSucc 22615,
    Int.ofNat 7018, Int.negSucc 1840, Int.ofNat 399, Int.negSucc 67, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 71933863, Int.ofNat 147213482, Int.negSucc 143448713, Int.ofNat 146276585, Int.negSucc 141415531, Int.ofNat 142809916, Int.negSucc 135498748, Int.ofNat 133764925,
    Int.negSucc 122208347, Int.ofNat 115107140, Int.negSucc 97580814, Int.ofNat 82948955, Int.negSucc 58716336, Int.ofNat 35629481, Int.negSucc 6214292, Int.negSucc 23396049,
    Int.ofNat 53033078, Int.negSucc 82941569, Int.ofNat 104320578, Int.negSucc 124099597, Int.ofNat 127516927, Int.negSucc 125825406, Int.ofNat 105578013, Int.negSucc 77194520,
    Int.ofNat 37965571, Int.ofNat 8220781, Int.negSucc 48691728, Int.ofNat 87867531, Int.negSucc 105507062, Int.ofNat 109105792, Int.negSucc 89975174, Int.ofNat 50433031,
    Int.negSucc 6499657, Int.negSucc 45105907, Int.ofNat 78202164, Int.negSucc 90647827, Int.ofNat 81544889, Int.negSucc 39043079, Int.negSucc 4124802, Int.ofNat 49059754,
    Int.negSucc 76388175, Int.ofNat 62846265, Int.negSucc 37421981, Int.negSucc 6662032, Int.ofNat 47688519, Int.negSucc 44939801, Int.ofNat 35841577, Int.negSucc 5826423,
    Int.negSucc 26310729, Int.ofNat 18385858, Int.negSucc 9891786, Int.ofNat 1404423, Int.ofNat 3546484, Int.negSucc 4583302, Int.ofNat 3297104, Int.negSucc 1511717,
    Int.ofNat 259526, Int.ofNat 279194, Int.negSucc 352733, Int.ofNat 248490, Int.negSucc 132678, Int.ofNat 57970, Int.negSucc 21331, Int.ofNat 6674,
    Int.negSucc 1768, Int.ofNat 388, Int.negSucc 66, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 13536818, Int.ofNat 29906562, Int.negSucc 27967408, Int.ofNat 31670563, Int.negSucc 30497052, Int.ofNat 34841998, Int.negSucc 34156847, Int.ofNat 38612259,
    Int.negSucc 37957050, Int.ofNat 41584138, Int.negSucc 40292144, Int.ofNat 41721724, Int.negSucc 38963323, Int.ofNat 36600621, Int.negSucc 31591458, Int.ofNat 24212236,
    Int.negSucc 16654360, Int.ofNat 4435221, Int.ofNat 4857420, Int.negSucc 19199487, Int.ofNat 27793509, Int.negSucc 38663781, Int.ofNat 42727790, Int.negSucc 43422295,
    Int.ofNat 39348439, Int.negSucc 26528486, Int.ofNat 13949034, Int.ofNat 7159290, Int.negSucc 22617770, Int.ofNat 37697118, Int.negSucc 45335918, Int.ofNat 40367820,
    Int.negSucc 31736759, Int.ofNat 8695877, Int.ofNat 11803830, Int.negSucc 30231348, Int.ofNat 43286037, Int.negSucc 35509937, Int.ofNat 24528097, Int.negSucc 520223,
    Int.negSucc 23119408, Int.ofNat 30680480, Int.negSucc 34207097, Int.ofNat 19796650, Int.ofNat 2420611, Int.negSucc 10065565, Int.ofNat 21247898, Int.negSucc 17238743,
    Int.ofNat 4441760, Int.negSucc 5489187, Int.negSucc 948969, Int.ofNat 4033438, Int.negSucc 4114539, Int.ofNat 2670353, Int.negSucc 1093874, Int.ofNat 80735,
    Int.ofNat 316890, Int.negSucc 339675, Int.ofNat 229949, Int.negSucc 121218, Int.ofNat 52866, Int.negSucc 19529, Int.ofNat 6155, Int.negSucc 1647,
    Int.ofNat 365, Int.negSucc 63, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 49410036, Int.negSucc 103273930, Int.ofNat 99266600, Int.negSucc 104112268, Int.ofNat 100071015, Int.negSucc 104648265, Int.ofNat 99620798, Int.negSucc 102600424,
    Int.ofNat 95273376, Int.negSucc 94694126, Int.ofNat 83657010, Int.negSucc 77235468, Int.ofNat 61514584, Int.negSucc 47432637, Int.ofNat 27330920, Int.negSucc 5591266,
    Int.negSucc 16362628, Int.ofNat 42309591, Int.negSucc 60878514, Int.ofNat 83220212, Int.negSucc 91347132, Int.ofNat 99356088, Int.negSucc 91151984, Int.ofNat 76397886,
    Int.negSucc 51760065, Int.ofNat 16152287, Int.ofNat 15584517, Int.negSucc 54360825, Int.ofNat 75945157, Int.negSucc 90395731, Int.ofNat 86065149, Int.negSucc 60170313,
    Int.ofNat 29596092, Int.ofNat 18077576, Int.negSucc 52553186, Int.ofNat 74635730, Int.negSucc 80718179, Int.ofNat 50254362, Int.negSucc 18272724, Int.negSucc 26757035,
    Int.ofNat 61335096, Int.negSucc 59399114, Int.ofNat 49255612, Int.negSucc 12812194, Int.negSucc 27984438, Int.ofNat 31163844, Int.negSucc 36624372, Int.ofNat 17138575,
    Int.ofNat 10378892, Int.negSucc 2496195, Int.ofNat 4053320, Int.negSucc 3482860, Int.ofNat 2036214, Int.negSucc 711595, Int.negSucc 67052, Int.ofNat 336542,
    Int.negSucc 317582, Int.ofNat 207071, Int.negSucc 107713, Int.ofNat 46849, Int.negSucc 17360, Int.ofNat 5508, Int.negSucc 1487, Int.ofNat 333,
    Int.negSucc 58, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 38257211, Int.ofNat 79315052, Int.negSucc 76514059, Int.ofNat 79280482, Int.negSucc 76102005, Int.ofNat 78348978, Int.negSucc 74061806, Int.ofNat 74838119,
    Int.negSucc 68471875, Int.ofNat 66437987, Int.negSucc 57032841, Int.ofNat 50745790, Int.negSucc 37810201, Int.ofNat 26334729, Int.negSucc 10501724, Int.negSucc 5641699,
    Int.ofNat 21967844, Int.negSucc 39798032, Int.ofNat 52295955, Int.negSucc 66040305, Int.ofNat 69494781, Int.negSucc 72006000, Int.ofNat 62870303, Int.negSucc 49486847,
    Int.ofNat 29266397, Int.negSucc 3053568, Int.negSucc 19785651, Int.ofNat 45372268, Int.negSucc 57950651, Int.ofNat 64512890, Int.negSucc 57442322, Int.ofNat 36551611,
    Int.negSucc 13101788, Int.negSucc 19663567, Int.ofNat 41645055, Int.negSucc 53634446, Int.ofNat 53694859, Int.negSucc 29827414, Int.ofNat 6190498, Int.ofNat 23891554,
    Int.negSucc 44785121, Int.ofNat 39829695, Int.negSucc 29625628, Int.ofNat 3242389, Int.ofNat 23683927, Int.negSucc 22984707, Int.ofNat 23557755, Int.negSucc 8038472,
    Int.negSucc 10856397, Int.ofNat 3702753, Int.negSucc 2768208, Int.ofNat 1441695, Int.negSucc 386321, Int.negSucc 177065, Int.ofNat 337920, Int.negSucc 288111,
    Int.ofNat 181392, Int.negSucc 93085, Int.ofNat 40349, Int.negSucc 14986, Int.ofNat 4783, Int.negSucc 1301, Int.ofNat 295, Int.negSucc 52,
    Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 13157250, Int.negSucc 26939404, Int.ofNat 26170657, Int.negSucc 26642750, Int.ofNat 25599527, Int.negSucc 25763325, Int.ofNat 24197283, Int.negSucc 23761546,
    Int.ofNat 21357454, Int.negSucc 19943568, Int.ofNat 16423218, Int.negSucc 13682121, Int.ofNat 8979406, Int.negSucc 4799826, Int.negSucc 711478, Int.ofNat 5926273,
    Int.negSucc 11246034, Int.ofNat 16350165, Int.negSucc 19893316, Int.ofNat 23052580, Int.negSucc 23133657, Int.ofNat 22433877, Int.negSucc 18242540, Int.ofNat 12913969,
    Int.negSucc 5592635, Int.negSucc 2656609, Int.ofNat 9731874, Int.negSucc 16490318, Int.ofNat 19130015, Int.negSucc 19458574, Int.ofNat 15602857, Int.negSucc 8337680,
    Int.ofNat 513500, Int.ofNat 8691733, Int.negSucc 14218459, Int.ofNat 16197800, Int.negSucc 14359611, Int.ofNat 6430332, Int.ofNat 1044898, Int.negSucc 9082884,
    Int.ofNat 13711975, Int.negSucc 10794791, Int.ofNat 6448645, Int.ofNat 1522525, Int.negSucc 8609976, Int.ofNat 7244061, Int.negSucc 5965502, Int.ofNat 657531,
    Int.ofNat 4668340, Int.negSucc 2049567, Int.ofNat 923514, Int.negSucc 130460, Int.negSucc 247635, Int.ofNat 322866, Int.negSucc 253492, Int.ofNat 154511,
    Int.negSucc 78225, Int.ofNat 33774, Int.negSucc 12565, Int.ofNat 4031, Int.negSucc 1105, Int.ofNat 252, Int.negSucc 45, Int.ofNat 4,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3873517, Int.negSucc 8361957, Int.ofNat 7846031, Int.negSucc 8557184, Int.ofNat 8100259, Int.negSucc 8851560, Int.ofNat 8376384, Int.negSucc 9044037,
    Int.ofNat 8441162, Int.negSucc 8824327, Int.ofNat 7965992, Int.negSucc 7801116, Int.ofNat 6575917, Int.negSucc 5601446, Int.ofNat 3978625, Int.negSucc 2072480,
    Int.ofNat 189455, Int.ofNat 2432729, Int.negSucc 4197405, Int.ofNat 6813291, Int.negSucc 7858042, Int.ofNat 9289327, Int.negSucc 8987804, Int.ofNat 8088328,
    Int.negSucc 6189440, Int.ofNat 2776166, Int.ofNat 151485, Int.negSucc 4458769, Int.ofNat 6916895, Int.negSucc 9037406, Int.ofNat 9246434, Int.negSucc 6922169,
    Int.ofNat 4240028, Int.ofNat 992519, Int.negSucc 4794364, Int.ofNat 7659302, Int.negSucc 9008960, Int.ofNat 5946260, Int.negSucc 2921244, Int.negSucc 2230818,
    Int.ofNat 6391227, Int.negSucc 6534144, Int.ofNat 6064196, Int.negSucc 2188201, Int.negSucc 2399107, Int.ofNat 2863485, Int.negSucc 4111000, Int.ofNat 2320439,
    Int.ofNat 583822, Int.ofNat 504384, Int.ofNat 52814, Int.negSucc 281592, Int.ofNat 294783, Int.negSucc 216221, Int.ofNat 127928, Int.negSucc 63912,
    Int.ofNat 27474, Int.negSucc 10233, Int.ofNat 3298, Int.negSucc 910, Int.ofNat 209, Int.negSucc 37, Int.ofNat 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9204194, Int.ofNat 19292018, Int.negSucc 18433591, Int.ofNat 19337932, Int.negSucc 18410208, Int.ofNat 19218304, Int.negSucc 18043137, Int.ofNat 18516129,
    Int.negSucc 16859237, Int.ofNat 16647663, Int.negSucc 14277057, Int.ofNat 12983562, Int.negSucc 9777159, Int.ofNat 7105690, Int.negSucc 3207446, Int.negSucc 789020,
    Int.ofNat 4811626, Int.negSucc 9445072, Int.ofNat 12557279, Int.negSucc 16364290, Int.ofNat 17294958, Int.negSucc 18339329, Int.ofNat 16184637, Int.negSucc 13040659,
    Int.ofNat 8088722, Int.negSucc 1301939, Int.negSucc 4452026, Int.ofNat 11451585, Int.negSucc 14826461, Int.ofNat 16966135, Int.negSucc 15452753, Int.ofNat 10057197,
    Int.negSucc 4164565, Int.negSucc 4845447, Int.ofNat 10779643, Int.negSucc 14340160, Int.ofNat 14811328, Int.negSucc 8341849, Int.ofNat 2273705, Int.ofNat 6180863,
    Int.negSucc 12119855, Int.ofNat 10872954, Int.negSucc 8579901, Int.ofNat 1356540, Int.ofNat 6071131, Int.negSucc 5737774, Int.ofNat 6450116, Int.negSucc 2419546,
    Int.negSucc 2603948, Int.ofNat 168320, Int.negSucc 285062, Int.ofNat 257938, Int.negSucc 178739, Int.ofNat 102914, Int.negSucc 50757, Int.ofNat 21719,
    Int.negSucc 8094, Int.ofNat 2619, Int.negSucc 728, Int.ofNat 169, Int.negSucc 30, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_HH_ccc4_M : List (List Int) := st_HH_ccc4_p0 ++ st_HH_ccc4_p1 ++ st_HH_ccc4_p2 ++ st_HH_ccc4_p3 ++ st_HH_ccc4_p4 ++ st_HH_ccc4_p5 ++ st_HH_ccc4_p6 ++ st_HH_ccc4_p7 ++ st_HH_ccc4_p8 ++ st_HH_ccc4_p9
def st_HH_ccc4 : List (List Int) × Nat := (st_HH_ccc4_M, 1249640763456948937)
private theorem cert_HH_ccc4_s0 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 0 (st_HH_ccc4).1 1244191576565176506 = true := by decide +kernel
private theorem cert_HH_ccc4_s1 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 16 (st_HH_ccc4).1 3998513791399181 = true := by decide +kernel
private theorem cert_HH_ccc4_s2 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 32 (st_HH_ccc4).1 17447125541991 = true := by decide +kernel
private theorem cert_HH_ccc4_s3 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 48 (st_HH_ccc4).1 9276599342037 = true := by decide +kernel
private theorem cert_HH_ccc4_s4 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 64 (st_HH_ccc4).1 1930934841657 = true := by decide +kernel
private theorem cert_HH_ccc4_sj :
    bsCheckConv80Join (bsPrepC2 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_HH_ccc4 1244191576565176506 3998513791399181 17447125541991 9276599342037 1930934841657 = true := by decide +kernel

theorem cert_HH_ccc4 :
    bTube2DEq (fStageC2Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc4 = true :=
  cert_fStageC2Chunk_split5 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_HH_ccc4
    1244191576565176506 3998513791399181 17447125541991 9276599342037 1930934841657 cert_HH_ccc4_s0 cert_HH_ccc4_s1 cert_HH_ccc4_s2 cert_HH_ccc4_s3 cert_HH_ccc4_s4 cert_HH_ccc4_sj

end TruthMines.UnconditionalPrimeGaps
