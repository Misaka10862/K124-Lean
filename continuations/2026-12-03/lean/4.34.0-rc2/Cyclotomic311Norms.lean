import Cyclotomic311ValueNorm
namespace K124.Period311
open NumberField
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def tuple (a b c d e : ℤ) : Vec := ![a,b,c,d,e]

structure Witness where
  prime : ℕ
  signedNorm : ℤ
  v : Vec
  u₂ : Vec
  u₃ : Vec
  u₄ : Vec

abbrev Good (w : Witness) :=
  w.signedNorm.natAbs = w.prime ∧
  (∀ k, vecMul w.v (rotate w.v) k = w.u₂ k) ∧
  (∀ k, vecMul w.u₂ (rotate (rotate w.v)) k = w.u₃ k) ∧
  (∀ k, vecMul w.u₃ (rotate (rotate (rotate w.v))) k = w.u₄ k) ∧
  (∀ k, vecMul w.u₄ (rotate (rotate (rotate (rotate w.v)))) k = -w.signedNorm)

theorem normVec_of_good {w : Witness} (h : Good w) : normVec w.v = fun _ => -w.signedNorm := by
  dsimp only [normVec]
  rw [funext h.2.1, funext h.2.2.1, funext h.2.2.2.1, funext h.2.2.2.2]

private def w7 : Witness := ⟨7, (7), (tuple (-17) (-16) (-20) (-16) (-15)), (tuple (-19) (-21) (-20) (-25) (-20)), (tuple (-40) (-37) (-42) (-40) (-50)), (tuple (-157) (-123) (-115) (-131) (-124))⟩
private theorem good7 : Good w7 := by decide +kernel
private def w11 : Witness := ⟨11, (-11), (tuple (18) (14) (13) (15) (14)), (tuple (48) (43) (38) (41) (41)), (tuple (-24) (-8) (-12) (-18) (-13)), (tuple (-25) (-33) (-26) (-23) (-27))⟩
private theorem good11 : Good w11 := by decide +kernel
private def w13 : Witness := ⟨13, (13), (tuple (-3) (-3) (-3) (-3) (-4)), (tuple (2) (2) (3) (2) (2)), (tuple (-5) (-6) (-5) (-5) (-6)), (tuple (8) (8) (11) (7) (4))⟩
private theorem good13 : Good w13 := by decide +kernel
private def w41 : Witness := ⟨41, (41), (tuple (14) (16) (15) (19) (15)), (tuple (10) (12) (11) (15) (10)), (tuple (-29) (-34) (-33) (-41) (-33)), (tuple (36) (37) (38) (48) (39))⟩
private theorem good41 : Good w41 := by decide +kernel
private def w47 : Witness := ⟨47, (47), (tuple (12) (11) (12) (12) (14)), (tuple (-153) (-126) (-126) (-135) (-142)), (tuple (553) (430) (404) (461) (439)), (tuple (-109) (-68) (-69) (-87) (-76))⟩
private theorem good47 : Good w47 := by decide +kernel
private def w61 : Witness := ⟨61, (-61), (tuple (2167) (2478) (2346) (2982) (2327)), (tuple (-101) (-75) (-106) (-69) (-148)), (tuple (368) (375) (352) (438) (356)), (tuple (135) (193) (119) (63) (134))⟩
private theorem good61 : Good w61 := by decide +kernel
private def w83 : Witness := ⟨83, (83), (tuple (-7) (-9) (-7) (-6) (-7)), (tuple (-40) (-37) (-48) (-36) (-36)), (tuple (154) (181) (167) (220) (161)), (tuple (-892) (-831) (-949) (-898) (-1144))⟩
private theorem good83 : Good w83 := by decide +kernel
private def w89 : Witness := ⟨89, (89), (tuple (17) (13) (12) (14) (13)), (tuple (79) (74) (64) (68) (69)), (tuple (87) (109) (95) (82) (91)), (tuple (38) (31) (56) (35) (30))⟩
private theorem good89 : Good w89 := by decide +kernel
private def w113 : Witness := ⟨113, (113), (tuple (13) (12) (14) (13) (16)), (tuple (-13) (-10) (-9) (-11) (-11)), (tuple (-2) (-8) (-2) (-1) (1)), (tuple (141) (137) (174) (136) (135))⟩
private theorem good113 : Good w113 := by decide +kernel
private def w293 : Witness := ⟨293, (293), (tuple (11) (11) (16) (10) (6)), (tuple (-130) (-99) (-85) (-106) (-101)), (tuple (150) (108) (203) (142) (110)), (tuple (12872) (12199) (15527) (12095) (11261))⟩
private theorem good293 : Good w293 := by decide +kernel
private def w311 : Witness := ⟨311, (-311), (tuple (-328) (-376) (-356) (-453) (-353)), (tuple (383) (438) (415) (530) (411)), (tuple (-813) (-942) (-890) (-1138) (-882)), (tuple (8753) (10017) (9493) (12088) (9409))⟩
private theorem good311 : Good w311 := by decide +kernel
private def w331 : Witness := ⟨331, (-331), (tuple (1137) (1300) (1231) (1565) (1221)), (tuple (-1238) (-1148) (-1318) (-1240) (-1591)), (tuple (735) (624) (579) (688) (609)), (tuple (3045) (3928) (3000) (2772) (3175))⟩
private theorem good331 : Good w331 := by decide +kernel
private def w379 : Witness := ⟨379, (-379), (tuple (73) (56) (50) (60) (57)), (tuple (-143) (-147) (-120) (-125) (-132)), (tuple (-2538) (-2379) (-3068) (-2384) (-2206)), (tuple (2359) (2233) (2883) (2193) (2056))⟩
private theorem good379 : Good w379 := by decide +kernel
private def w397 : Witness := ⟨397, (-397), (tuple (84) (96) (91) (115) (90)), (tuple (-298) (-353) (-324) (-431) (-307)), (tuple (848) (1022) (920) (1258) (855)), (tuple (853) (815) (922) (905) (1091))⟩
private theorem good397 : Good w397 := by decide +kernel
private def w457 : Witness := ⟨457, (457), (tuple (8) (8) (8) (11) (8)), (tuple (35) (44) (35) (38) (38)), (tuple (209) (233) (233) (272) (218)), (tuple (-1771) (-2032) (-1909) (-2410) (-1897))⟩
private theorem good457 : Good w457 := by decide +kernel
private def w479 : Witness := ⟨479, (479), (tuple (-14) (-14) (-16) (-15) (-13)), (tuple (-193) (-222) (-209) (-268) (-207)), (tuple (219) (210) (230) (232) (264)), (tuple (683) (567) (523) (622) (553))⟩
private theorem good479 : Good w479 := by decide +kernel
private def w509 : Witness := ⟨509, (-509), (tuple (-3440) (-3934) (-3724) (-4733) (-3694)), (tuple (1849) (2128) (2003) (2568) (1972)), (tuple (11003) (12589) (11925) (15148) (11834)), (tuple (5175) (5844) (5607) (7112) (5597))⟩
private theorem good509 : Good w509 := by decide +kernel
private def w571 : Witness := ⟨571, (-571), (tuple (48) (38) (37) (40) (38)), (tuple (8) (15) (14) (18) (13)), (tuple (-149) (-129) (-144) (-132) (-127)), (tuple (1522) (1087) (1016) (1113) (1117))⟩
private theorem good571 : Good w571 := by decide +kernel
private def w607 : Witness := ⟨607, (607), (tuple (6) (5) (4) (5) (5)), (tuple (-25) (-31) (-21) (-22) (-26)), (tuple (-188) (-169) (-234) (-179) (-160)), (tuple (365) (354) (418) (380) (334))⟩
private theorem good607 : Good w607 := by decide +kernel
private def w673 : Witness := ⟨673, (-673), (tuple (-16) (-19) (-16) (-14) (-18)), (tuple (81) (76) (86) (81) (102)), (tuple (7) (24) (8) (-5) (9)), (tuple (-1685) (-1882) (-1729) (-1619) (-1950))⟩
private theorem good673 : Good w673 := by decide +kernel
private def w683 : Witness := ⟨683, (683), (tuple (14) (13) (15) (14) (17)), (tuple (-43) (-36) (-36) (-39) (-41)), (tuple (134) (115) (132) (130) (159)), (tuple (-82) (-26) (24) (-41) (-16))⟩
private theorem good683 : Good w683 := by decide +kernel
private def w709 : Witness := ⟨709, (-709), (tuple (299) (283) (360) (280) (258)), (tuple (-464) (-453) (-595) (-444) (-413)), (tuple (3874) (3632) (4683) (3640) (3372)), (tuple (173616) (164377) (208955) (163041) (151821))⟩
private theorem good709 : Good w709 := by decide +kernel
private def w727 : Witness := ⟨727, (-727), (tuple (-103) (-98) (-122) (-97) (-93)), (tuple (-1224) (-1156) (-1452) (-1145) (-1069)), (tuple (-5931) (-5739) (-7056) (-5563) (-5255)), (tuple (-186989) (-177022) (-225009) (-175586) (-163502))⟩
private theorem good727 : Good w727 := by decide +kernel
private def w743 : Witness := ⟨743, (-743), (tuple (-31) (-34) (-33) (-40) (-32)), (tuple (-361) (-413) (-391) (-496) (-387)), (tuple (-209) (-247) (-236) (-298) (-222)), (tuple (-2086) (-2489) (-2359) (-3033) (-2318))⟩
private theorem good743 : Good w743 := by decide +kernel
private def w787 : Witness := ⟨787, (787), (tuple (2) (1) (3) (0) (1)), (tuple (153) (172) (166) (205) (165)), (tuple (-152) (-119) (-162) (-114) (-223)), (tuple (-384) (-304) (-328) (-317) (-388))⟩
private theorem good787 : Good w787 := by decide +kernel
private def w887 : Witness := ⟨887, (-887), (tuple (-28) (-31) (-31) (-36) (-29)), (tuple (-629) (-716) (-682) (-859) (-675)), (tuple (-1214) (-1351) (-1312) (-1606) (-1345)), (tuple (364) (438) (354) (545) (288))⟩
private theorem good887 : Good w887 := by decide +kernel
private def w953 : Witness := ⟨953, (953), (tuple (64297) (73528) (69608) (88474) (69045)), (tuple (56167) (64201) (60804) (77235) (60344)), (tuple (67896) (77697) (73580) (93500) (72998)), (tuple (-82419) (-94241) (-89143) (-113267) (-88416))⟩
private theorem good953 : Good w953 := by decide +kernel
private def w1019 : Witness := ⟨1019, (-1019), (tuple (11) (10) (11) (11) (14)), (tuple (-95) (-75) (-72) (-80) (-79)), (tuple (-25) (-44) (-49) (-36) (-64)), (tuple (338) (230) (126) (250) (235))⟩
private theorem good1019 : Good w1019 := by decide +kernel
private def w1049 : Witness := ⟨1049, (1049), (tuple (75) (95) (74) (69) (79)), (tuple (-171) (-266) (-138) (-156) (-208)), (tuple (-407) (-345) (-514) (-257) (-308)), (tuple (-1377) (-1579) (-1494) (-1822) (-1448))⟩
private theorem good1049 : Good w1049 := by decide +kernel
private def w1123 : Witness := ⟨1123, (1123), (tuple (17) (19) (30) (18) (16)), (tuple (24) (13) (91) (34) (15)), (tuple (15412) (14464) (18627) (14478) (13406)), (tuple (77922) (73769) (93791) (73159) (68135))⟩
private theorem good1123 : Good w1123 := by decide +kernel
private def w1153 : Witness := ⟨1153, (-1153), (tuple (-19) (-21) (-21) (-26) (-20)), (tuple (-193) (-223) (-206) (-272) (-214)), (tuple (2017) (2331) (2187) (2817) (2142)), (tuple (1572) (1558) (1689) (1732) (1941))⟩
private theorem good1153 : Good w1153 := by decide +kernel
private def w1193 : Witness := ⟨1193, (-1193), (tuple (38) (47) (38) (38) (40)), (tuple (-105) (-140) (-100) (-95) (-114)), (tuple (-679) (-762) (-742) (-895) (-713)), (tuple (2811) (3280) (3007) (3707) (3002))⟩
private theorem good1193 : Good w1193 := by decide +kernel
private def w1229 : Witness := ⟨1229, (-1229), (tuple (42) (31) (27) (33) (28)), (tuple (2808) (2235) (2061) (2340) (2228)), (tuple (8336) (8873) (7339) (7375) (7859)), (tuple (6533) (8176) (6486) (6027) (6830))⟩
private theorem good1229 : Good w1229 := by decide +kernel
private def w1231 : Witness := ⟨1231, (1231), (tuple (-218) (-170) (-158) (-181) (-171)), (tuple (1173) (868) (827) (966) (897)), (tuple (1145) (1188) (1036) (1016) (1062)), (tuple (-959) (-745) (-949) (-830) (-747))⟩
private theorem good1231 : Good w1231 := by decide +kernel
private def w1237 : Witness := ⟨1237, (-1237), (tuple (123) (143) (135) (173) (134)), (tuple (956) (1092) (1035) (1314) (1028)), (tuple (433) (422) (403) (485) (424)), (tuple (6420) (6866) (6479) (8099) (6518))⟩
private theorem good1237 : Good w1237 := by decide +kernel
private def w1259 : Witness := ⟨1259, (1259), (tuple (-11) (-13) (-11) (-10) (-11)), (tuple (-112) (-117) (-128) (-104) (-104)), (tuple (-222) (-187) (-281) (-176) (-175)), (tuple (444) (473) (515) (546) (420))⟩
private theorem good1259 : Good w1259 := by decide +kernel
private def w1291 : Witness := ⟨1291, (-1291), (tuple (-4) (-9) (-14) (-9) (-19)), (tuple (5049) (4089) (3749) (4224) (4054)), (tuple (49466) (62791) (49096) (45691) (52206)), (tuple (31599) (30044) (37924) (29664) (27704))⟩
private theorem good1291 : Good w1291 := by decide +kernel
private def w1321 : Witness := ⟨1321, (1321), (tuple (-42) (-39) (-44) (-42) (-53)), (tuple (-387) (-303) (-280) (-321) (-303)), (tuple (-791) (-1028) (-796) (-736) (-853)), (tuple (2121) (2061) (2591) (2000) (1870))⟩
private theorem good1321 : Good w1321 := by decide +kernel
private def w1327 : Witness := ⟨1327, (1327), (tuple (-11) (-10) (-10) (-11) (-10)), (tuple (-59) (-56) (-55) (-63) (-59)), (tuple (-496) (-404) (-396) (-431) (-439)), (tuple (-3057) (-2427) (-2262) (-2578) (-2437))⟩
private theorem good1327 : Good w1327 := by decide +kernel
private def w1409 : Witness := ⟨1409, (-1409), (tuple (12) (12) (15) (11) (9)), (tuple (-130) (-120) (-151) (-121) (-112)), (tuple (-201) (-164) (-257) (-189) (-167)), (tuple (-6238) (-5899) (-7502) (-5840) (-5401))⟩
private theorem good1409 : Good w1409 := by decide +kernel
private def w1429 : Witness := ⟨1429, (1429), (tuple (18) (21) (18) (17) (20)), (tuple (-31) (-37) (-23) (-27) (-32)), (tuple (774) (997) (757) (712) (824)), (tuple (1040) (916) (1277) (991) (917))⟩
private theorem good1429 : Good w1429 := by decide +kernel
private def w1439 : Witness := ⟨1439, (-1439), (tuple (-37) (-47) (-37) (-34) (-39)), (tuple (-130) (-99) (-172) (-122) (-100)), (tuple (908) (957) (1033) (1082) (895)), (tuple (-1212) (-1331) (-1327) (-1598) (-1312))⟩
private theorem good1439 : Good w1439 := by decide +kernel
private def w1487 : Witness := ⟨1487, (1487), (tuple (29) (30) (29) (35) (30)), (tuple (-513) (-459) (-504) (-496) (-595)), (tuple (13439) (10486) (9779) (11176) (10594)), (tuple (272) (1238) (758) (428) (783))⟩
private theorem good1487 : Good w1487 := by decide +kernel
private def w1523 : Witness := ⟨1523, (1523), (tuple (-4) (-3) (-4) (-3) (-3)), (tuple (35) (39) (39) (42) (36)), (tuple (52) (37) (64) (23) (38)), (tuple (-415) (-526) (-488) (-642) (-498))⟩
private theorem good1523 : Good w1523 := by decide +kernel
private def w1531 : Witness := ⟨1531, (1531), (tuple (-24) (-23) (-26) (-25) (-31)), (tuple (-53) (-73) (-111) (-82) (-148)), (tuple (1732) (1461) (1326) (1465) (1436)), (tuple (1763) (2342) (1804) (1652) (1940))⟩
private theorem good1531 : Good w1531 := by decide +kernel
private def w1579 : Witness := ⟨1579, (-1579), (tuple (211) (195) (225) (213) (271)), (tuple (-269) (-205) (-187) (-221) (-207)), (tuple (-5171) (-6561) (-5131) (-4777) (-5461)), (tuple (13847) (13073) (16717) (12983) (11971))⟩
private theorem good1579 : Good w1579 := by decide +kernel
private def w1601 : Witness := ⟨1601, (-1601), (tuple (-5) (3) (-11) (-5) (0)), (tuple (3606) (3420) (4335) (3392) (3158)), (tuple (-83) (-418) (109) (-829) (-418)), (tuple (-718) (-844) (-859) (-973) (-516))⟩
private theorem good1601 : Good w1601 := by decide +kernel
private def w1697 : Witness := ⟨1697, (-1697), (tuple (48) (38) (35) (40) (38)), (tuple (-184) (-257) (-194) (-174) (-207)), (tuple (-731) (-759) (-816) (-680) (-677)), (tuple (-42) (87) (-92) (101) (61))⟩
private theorem good1697 : Good w1697 := by decide +kernel
private def w1723 : Witness := ⟨1723, (1723), (tuple (121) (113) (138) (116) (122)), (tuple (-678) (-483) (-373) (-536) (-509)), (tuple (-6716) (-7124) (-7583) (-6270) (-6300)), (tuple (944666) (894325) (1136745) (887085) (826087))⟩
private theorem good1723 : Good w1723 := by decide +kernel
private def w1753 : Witness := ⟨1753, (-1753), (tuple (19) (12) (12) (15) (13)), (tuple (676) (800) (638) (613) (681)), (tuple (2887) (3567) (2828) (2651) (2993)), (tuple (4145) (5174) (4165) (3860) (4330))⟩
private theorem good1753 : Good w1753 := by decide +kernel
private def w1777 : Witness := ⟨1777, (1777), (tuple (6) (4) (4) (5) (5)), (tuple (-23) (2) (-9) (-16) (-7)), (tuple (-143) (-252) (-90) (-128) (-190)), (tuple (-2017) (-1915) (-2393) (-1870) (-1759))⟩
private theorem good1777 : Good w1777 := by decide +kernel
private def w1783 : Witness := ⟨1783, (-1783), (tuple (52) (50) (62) (49) (46)), (tuple (-669) (-656) (-791) (-678) (-608)), (tuple (1567) (1735) (1719) (2038) (1660)), (tuple (-1573) (-1560) (-1689) (-1740) (-1845))⟩
private theorem good1783 : Good w1783 := by decide +kernel
private def w1789 : Witness := ⟨1789, (1789), (tuple (-45) (-59) (-44) (-41) (-46)), (tuple (-84) (-126) (-83) (-79) (-99)), (tuple (4383) (5546) (4362) (4051) (4616)), (tuple (-1752) (-1436) (-2233) (-1660) (-1460))⟩
private theorem good1789 : Good w1789 := by decide +kernel
private def w1867 : Witness := ⟨1867, (-1867), (tuple (-32) (-25) (-23) (-26) (-25)), (tuple (-101) (-146) (-110) (-97) (-117)), (tuple (-44) (49) (32) (-18) (11)), (tuple (-1294) (-1632) (-1344) (-1335) (-1384))⟩
private theorem good1867 : Good w1867 := by decide +kernel
private def w1873 : Witness := ⟨1873, (1873), (tuple (-183) (-210) (-198) (-252) (-196)), (tuple (2582) (2420) (2751) (2630) (3293)), (tuple (-248) (-120) (-299) (-47) (-513)), (tuple (-7552) (-6715) (-8089) (-7670) (-9857))⟩
private theorem good1873 : Good w1873 := by decide +kernel
private def w1877 : Witness := ⟨1877, (-1877), (tuple (66) (78) (73) (95) (73)), (tuple (1078) (1234) (1167) (1485) (1156)), (tuple (-453) (-432) (-421) (-491) (-455)), (tuple (-6682) (-6653) (-6268) (-7728) (-6391))⟩
private theorem good1877 : Good w1877 := by decide +kernel
private def w1879 : Witness := ⟨1879, (-1879), (tuple (-55) (-41) (-36) (-44) (-39)), (tuple (2911) (2364) (2162) (2436) (2341)), (tuple (-10283) (-12301) (-10707) (-9536) (-10431)), (tuple (98628) (93379) (118742) (92625) (86250))⟩
private theorem good1879 : Good w1879 := by decide +kernel
private def w1907 : Witness := ⟨1907, (1907), (tuple (-11) (-8) (-7) (-7) (-8)), (tuple (-113) (-141) (-110) (-104) (-117)), (tuple (133) (76) (91) (102) (88)), (tuple (750) (1052) (702) (414) (789))⟩
private theorem good1907 : Good w1907 := by decide +kernel
private def w1913 : Witness := ⟨1913, (-1913), (tuple (124) (96) (89) (102) (97)), (tuple (-72) (-81) (-67) (-69) (-71)), (tuple (-434) (-376) (-433) (-385) (-360)), (tuple (-3147) (-3214) (-3032) (-3801) (-3085))⟩
private theorem good1913 : Good w1913 := by decide +kernel
private def w1949 : Witness := ⟨1949, (-1949), (tuple (-68) (-52) (-48) (-55) (-52)), (tuple (639) (492) (455) (526) (490)), (tuple (-8225) (-6389) (-5957) (-6828) (-6450)), (tuple (3665) (2500) (2451) (2958) (2683))⟩
private theorem good1949 : Good w1949 := by decide +kernel
private def w1979 : Witness := ⟨1979, (-1979), (tuple (1303) (1491) (1410) (1790) (1399)), (tuple (2997) (2794) (3192) (3028) (3837)), (tuple (-1585) (-1459) (-1361) (-1650) (-1407)), (tuple (26670) (34371) (26368) (24589) (27856))⟩
private theorem good1979 : Good w1979 := by decide +kernel
private def w1987 : Witness := ⟨1987, (1987), (tuple (1) (5) (10) (3) (3)), (tuple (-45) (24) (-92) (-44) (-2)), (tuple (-18949) (-17909) (-22820) (-17799) (-16554)), (tuple (-9919) (-9537) (-11866) (-9634) (-8822))⟩
private theorem good1987 : Good w1987 := by decide +kernel
private def w2131 : Witness := ⟨2131, (-2131), (tuple (2) (4) (1) (7) (4)), (tuple (522) (603) (562) (731) (565)), (tuple (1376) (1606) (1494) (1948) (1435)), (tuple (-1549) (-1731) (-1736) (-2051) (-1819))⟩
private theorem good2131 : Good w2131 := by decide +kernel
private def w2153 : Witness := ⟨2153, (2153), (tuple (-37) (-35) (-45) (-35) (-33)), (tuple (127) (117) (149) (117) (109)), (tuple (-647) (-619) (-771) (-605) (-579)), (tuple (-4935) (-4709) (-6019) (-4665) (-4305))⟩
private theorem good2153 : Good w2153 := by decide +kernel
private def w2293 : Witness := ⟨2293, (2293), (tuple (-37) (-25) (-23) (-25) (-26)), (tuple (28) (20) (15) (16) (16)), (tuple (-2465) (-1926) (-1793) (-2047) (-1936)), (tuple (3576) (3156) (2873) (3263) (3054))⟩
private theorem good2293 : Good w2293 := by decide +kernel
private def w2383 : Witness := ⟨2383, (2383), (tuple (82) (65) (62) (69) (65)), (tuple (93) (65) (61) (68) (68)), (tuple (-408) (-311) (-268) (-335) (-328)), (tuple (10555) (8162) (7630) (8630) (8238))⟩
private theorem good2383 : Good w2383 := by decide +kernel
private def w2399 : Witness := ⟨2399, (-2399), (tuple (-275) (-314) (-297) (-378) (-295)), (tuple (1326) (1515) (1435) (1821) (1426)), (tuple (-1902) (-2194) (-2089) (-2642) (-2073)), (tuple (-14414) (-16365) (-15456) (-19598) (-15350))⟩
private theorem good2399 : Good w2399 := by decide +kernel
private def w2411 : Witness := ⟨2411, (-2411), (tuple (-111) (-86) (-80) (-92) (-87)), (tuple (377) (497) (382) (351) (408)), (tuple (-1638) (-1515) (-2012) (-1542) (-1412)), (tuple (653) (883) (697) (1251) (846))⟩
private theorem good2411 : Good w2411 := by decide +kernel
private def w2437 : Witness := ⟨2437, (2437), (tuple (133) (126) (160) (125) (116)), (tuple (-341) (-382) (-375) (-451) (-357)), (tuple (-1478) (-1354) (-1566) (-1455) (-1929)), (tuple (2401) (1957) (1990) (2066) (2151))⟩
private theorem good2437 : Good w2437 := by decide +kernel
private def w2441 : Witness := ⟨2441, (-2441), (tuple (-57) (-52) (-58) (-56) (-69)), (tuple (-2039) (-1595) (-1480) (-1693) (-1600)), (tuple (-2526) (-3525) (-2676) (-2392) (-2838)), (tuple (-261) (25) (-669) (-291) (-68))⟩
private theorem good2441 : Good w2441 := by decide +kernel
private def w2447 : Witness := ⟨2447, (2447), (tuple (-62) (-71) (-68) (-88) (-67)), (tuple (99) (85) (108) (103) (133)), (tuple (-953) (-740) (-698) (-812) (-753)), (tuple (15675) (19851) (15569) (14598) (16572))⟩
private theorem good2447 : Good w2447 := by decide +kernel
private def w2473 : Witness := ⟨2473, (2473), (tuple (-83) (-94) (-90) (-116) (-89)), (tuple (29) (39) (30) (39) (28)), (tuple (-836) (-931) (-882) (-1114) (-876)), (tuple (-1351) (-1349) (-1593) (-2441) (-1510))⟩
private theorem good2473 : Good w2473 := by decide +kernel
private def w2477 : Witness := ⟨2477, (2477), (tuple (28) (19) (21) (24) (24)), (tuple (-297) (244) (41) (-157) (28)), (tuple (-44008) (-55934) (-43596) (-40639) (-46486)), (tuple (-9875) (-10444) (-11161) (-9215) (-9247))⟩
private theorem good2477 : Good w2477 := by decide +kernel
private def w2503 : Witness := ⟨2503, (2503), (tuple (-30) (-35) (-28) (-27) (-30)), (tuple (-621) (-793) (-611) (-573) (-658)), (tuple (24) (-125) (121) (18) (-64)), (tuple (336) (410) (345) (25) (281))⟩
private theorem good2503 : Good w2503 := by decide +kernel
private def w2539 : Witness := ⟨2539, (-2539), (tuple (19) (25) (24) (31) (23)), (tuple (-97) (-110) (-106) (-130) (-108)), (tuple (-619) (-485) (-442) (-521) (-474)), (tuple (803) (175) (176) (90) (298))⟩
private theorem good2539 : Good w2539 := by decide +kernel
private def w2549 : Witness := ⟨2549, (-2549), (tuple (105) (132) (105) (97) (110)), (tuple (-2415) (-2317) (-2886) (-2266) (-2129)), (tuple (1683) (1478) (2097) (1408) (1372)), (tuple (2458) (2402) (2988) (2438) (2013))⟩
private theorem good2549 : Good w2549 := by decide +kernel
private def w2579 : Witness := ⟨2579, (-2579), (tuple (58) (67) (63) (81) (62)), (tuple (804) (759) (859) (828) (1024)), (tuple (2628) (2141) (2105) (2293) (2349)), (tuple (2443) (2286) (2046) (2155) (2230))⟩
private theorem good2579 : Good w2579 := by decide +kernel
private def w2593 : Witness := ⟨2593, (-2593), (tuple (6) (6) (6) (7) (7)), (tuple (-55) (-46) (-53) (-48) (-65)), (tuple (39) (-4) (-46) (-4) (-80)), (tuple (1073) (859) (743) (862) (803))⟩
private theorem good2593 : Good w2593 := by decide +kernel
private def w2609 : Witness := ⟨2609, (-2609), (tuple (-3127) (-3576) (-3385) (-4303) (-3358)), (tuple (16621) (19031) (17996) (22912) (17825)), (tuple (7713) (8790) (8435) (10538) (8484)), (tuple (15358) (16974) (16120) (20296) (16137))⟩
private theorem good2609 : Good w2609 := by decide +kernel
private def w2657 : Witness := ⟨2657, (2657), (tuple (-52) (-42) (-41) (-45) (-46)), (tuple (-2316) (-1797) (-1678) (-1923) (-1817)), (tuple (818) (1216) (880) (784) (963)), (tuple (-2835) (-2797) (-3914) (-2775) (-2539))⟩
private theorem good2657 : Good w2657 := by decide +kernel
private def w2659 : Witness := ⟨2659, (-2659), (tuple (80) (64) (61) (68) (67)), (tuple (-3134) (-2549) (-2335) (-2625) (-2525)), (tuple (10894) (12686) (10185) (9845) (10870)), (tuple (-7725) (-9516) (-7758) (-7135) (-7993))⟩
private theorem good2659 : Good w2659 := by decide +kernel
private def w2683 : Witness := ⟨2683, (-2683), (tuple (73) (78) (74) (92) (74)), (tuple (-336) (-384) (-363) (-458) (-361)), (tuple (442) (414) (403) (465) (407)), (tuple (-11348) (-12525) (-11825) (-14878) (-11821))⟩
private theorem good2683 : Good w2683 := by decide +kernel
private def w2713 : Witness := ⟨2713, (2713), (tuple (-30) (-27) (-34) (-28) (-27)), (tuple (203) (217) (276) (199) (191)), (tuple (5023) (4972) (5902) (4706) (4515)), (tuple (84589) (80063) (101761) (79412) (73946))⟩
private theorem good2713 : Good w2713 := by decide +kernel
private def w2731 : Witness := ⟨2731, (-2731), (tuple (102) (95) (109) (103) (131)), (tuple (422) (324) (296) (345) (316)), (tuple (658) (879) (696) (627) (749)), (tuple (-1526) (-1574) (-1966) (-1455) (-1343))⟩
private theorem good2731 : Good w2731 := by decide +kernel
private def w2753 : Witness := ⟨2753, (-2753), (tuple (9) (4) (4) (4) (5)), (tuple (99) (135) (106) (95) (114)), (tuple (-1110) (-955) (-858) (-938) (-922)), (tuple (-6579) (-8363) (-6571) (-6223) (-6980))⟩
private theorem good2753 : Good w2753 := by decide +kernel
private def w2767 : Witness := ⟨2767, (-2767), (tuple (-2) (-1) (-2) (-2) (-3)), (tuple (-7) (-3) (-4) (-5) (-1)), (tuple (115) (144) (104) (106) (113)), (tuple (-345) (-383) (-373) (-290) (-244))⟩
private theorem good2767 : Good w2767 := by decide +kernel
private def w2819 : Witness := ⟨2819, (-2819), (tuple (-55) (-65) (-58) (-51) (-55)), (tuple (-3365) (-3174) (-4056) (-3160) (-2936)), (tuple (2961) (2779) (3580) (2839) (2586)), (tuple (-13793) (-13069) (-16502) (-13044) (-12330))⟩
private theorem good2819 : Good w2819 := by decide +kernel
private def w2939 : Witness := ⟨2939, (2939), (tuple (21) (22) (21) (26) (21)), (tuple (-40) (-43) (-43) (-55) (-44)), (tuple (104) (56) (49) (52) (69)), (tuple (1186) (1535) (1418) (1754) (1398))⟩
private theorem good2939 : Good w2939 := by decide +kernel
private def w3019 : Witness := ⟨3019, (3019), (tuple (3) (6) (4) (3) (4)), (tuple (99) (138) (101) (93) (111)), (tuple (406) (574) (374) (371) (461)), (tuple (-327) (-171) (-490) (-370) (-233))⟩
private theorem good3019 : Good w3019 := by decide +kernel
private def w3023 : Witness := ⟨3023, (-3023), (tuple (-53) (-35) (-25) (-37) (-22)), (tuple (19720) (15556) (14421) (16420) (15606)), (tuple (-71101) (-90132) (-70357) (-65623) (-74974)), (tuple (-19386) (-17670) (-23679) (-18219) (-16570))⟩
private theorem good3023 : Good w3023 := by decide +kernel
private def w3049 : Witness := ⟨3049, (-3049), (tuple (94) (107) (102) (126) (100)), (tuple (-1969) (-2236) (-2140) (-2675) (-2102)), (tuple (30645) (35002) (33174) (42093) (32943)), (tuple (-8949) (-9588) (-9617) (-11181) (-10214))⟩
private theorem good3049 : Good w3049 := by decide +kernel
private def w3061 : Witness := ⟨3061, (-3061), (tuple (-8) (-10) (-9) (-13) (-8)), (tuple (252) (235) (272) (255) (329)), (tuple (-660) (-484) (-446) (-528) (-477)), (tuple (2217) (2989) (2224) (2029) (2327))⟩
private theorem good3061 : Good w3061 := by decide +kernel
private def w3109 : Witness := ⟨3109, (3109), (tuple (43) (34) (33) (36) (34)), (tuple (73) (81) (69) (68) (71)), (tuple (-869) (-819) (-1064) (-816) (-756)), (tuple (-2090) (-2103) (-2127) (-2401) (-2000))⟩
private theorem good3109 : Good w3109 := by decide +kernel
private def w3121 : Witness := ⟨3121, (3121), (tuple (-22) (-21) (-23) (-22) (-28)), (tuple (-37) (-28) (-21) (-29) (-26)), (tuple (-370) (-472) (-370) (-347) (-406)), (tuple (1719) (1682) (2127) (1597) (1401))⟩
private theorem good3121 : Good w3121 := by decide +kernel
private def w3187 : Witness := ⟨3187, (3187), (tuple (-101) (-131) (-99) (-93) (-107)), (tuple (2869) (2745) (3435) (2693) (2525)), (tuple (-3587) (-3825) (-4037) (-3369) (-3381)), (tuple (33919) (32115) (40701) (31919) (29977))⟩
private theorem good3187 : Good w3187 := by decide +kernel
private def w3253 : Witness := ⟨3253, (3253), (tuple (28) (23) (22) (24) (24)), (tuple (-513) (-456) (-404) (-437) (-434)), (tuple (2189) (2710) (2248) (2031) (2271)), (tuple (-4765) (-4446) (-5851) (-4477) (-4124))⟩
private theorem good3253 : Good w3253 := by decide +kernel
private def w3389 : Witness := ⟨3389, (3389), (tuple (-299) (-278) (-316) (-300) (-379)), (tuple (-10795) (-8451) (-7862) (-8977) (-8508)), (tuple (-79638) (-101151) (-79024) (-73562) (-84084)), (tuple (-269887) (-255549) (-324659) (-253421) (-236042))⟩
private theorem good3389 : Good w3389 := by decide +kernel
private def w3467 : Witness := ⟨3467, (3467), (tuple (1) (3) (0) (0) (-1)), (tuple (1) (-24) (-16) (-6) (-19)), (tuple (-1651) (-2157) (-1673) (-1536) (-1777)), (tuple (-3894) (-4883) (-3934) (-3603) (-4036))⟩
private theorem good3467 : Good w3467 := by decide +kernel
private def w3547 : Witness := ⟨3547, (3547), (tuple (-17) (-16) (-18) (-16) (-22)), (tuple (306) (282) (317) (304) (379)), (tuple (-116) (28) (-5) (-63) (-3)), (tuple (-2860) (-3815) (-2763) (-2586) (-2873))⟩
private theorem good3547 : Good w3547 := by decide +kernel
private def w3643 : Witness := ⟨3643, (3643), (tuple (0) (0) (1) (2) (1)), (tuple (-44) (-53) (-51) (-45) (-59)), (tuple (-138) (12) (-37) (-89) (-44)), (tuple (-5059) (-6398) (-4996) (-4641) (-5353))⟩
private theorem good3643 : Good w3643 := by decide +kernel
private def w3671 : Witness := ⟨3671, (3671), (tuple (32) (37) (35) (46) (34)), (tuple (495) (460) (529) (499) (638)), (tuple (914) (676) (628) (731) (678)), (tuple (7607) (9866) (7533) (6975) (7959))⟩
private theorem good3671 : Good w3671 := by decide +kernel
private def w3691 : Witness := ⟨3691, (-3691), (tuple (157) (180) (170) (217) (168)), (tuple (2307) (2134) (2455) (2301) (2969)), (tuple (-2738) (-2316) (-2354) (-2497) (-2667)), (tuple (-2223) (-2739) (-2478) (-2204) (-2821))⟩
private theorem good3691 : Good w3691 := by decide +kernel

def witnesses : List Witness := [w7,w11,w13,w41,w47,w61,w83,w89,w113,w293,w311,w331,w379,w397,w457,w479,w509,w571,w607,w673,w683,w709,w727,w743,w787,w887,w953,w1019,w1049,w1123,w1153,w1193,w1229,w1231,w1237,w1259,w1291,w1321,w1327,w1409,w1429,w1439,w1487,w1523,w1531,w1579,w1601,w1697,w1723,w1753,w1777,w1783,w1789,w1867,w1873,w1877,w1879,w1907,w1913,w1949,w1979,w1987,w2131,w2153,w2293,w2383,w2399,w2411,w2437,w2441,w2447,w2473,w2477,w2503,w2539,w2549,w2579,w2593,w2609,w2657,w2659,w2683,w2713,w2731,w2753,w2767,w2819,w2939,w3019,w3023,w3049,w3061,w3109,w3121,w3187,w3253,w3389,w3467,w3547,w3643,w3671,w3691]
theorem witnesses_good (w : Witness) (h : w ∈ witnesses) : Good w := by
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good7
  · exact good11
  · exact good13
  · exact good41
  · exact good47
  · exact good61
  · exact good83
  · exact good89
  · exact good113
  · exact good293
  · exact good311
  · exact good331
  · exact good379
  · exact good397
  · exact good457
  · exact good479
  · exact good509
  · exact good571
  · exact good607
  · exact good673
  · exact good683
  · exact good709
  · exact good727
  · exact good743
  · exact good787
  · exact good887
  · exact good953
  · exact good1019
  · exact good1049
  · exact good1123
  · exact good1153
  · exact good1193
  · exact good1229
  · exact good1231
  · exact good1237
  · exact good1259
  · exact good1291
  · exact good1321
  · exact good1327
  · exact good1409
  · exact good1429
  · exact good1439
  · exact good1487
  · exact good1523
  · exact good1531
  · exact good1579
  · exact good1601
  · exact good1697
  · exact good1723
  · exact good1753
  · exact good1777
  · exact good1783
  · exact good1789
  · exact good1867
  · exact good1873
  · exact good1877
  · exact good1879
  · exact good1907
  · exact good1913
  · exact good1949
  · exact good1979
  · exact good1987
  · exact good2131
  · exact good2153
  · exact good2293
  · exact good2383
  · exact good2399
  · exact good2411
  · exact good2437
  · exact good2441
  · exact good2447
  · exact good2473
  · exact good2477
  · exact good2503
  · exact good2539
  · exact good2549
  · exact good2579
  · exact good2593
  · exact good2609
  · exact good2657
  · exact good2659
  · exact good2683
  · exact good2713
  · exact good2731
  · exact good2753
  · exact good2767
  · exact good2819
  · exact good2939
  · exact good3019
  · exact good3023
  · exact good3049
  · exact good3061
  · exact good3109
  · exact good3121
  · exact good3187
  · exact good3253
  · exact good3389
  · exact good3467
  · exact good3547
  · exact good3643
  · exact good3671
  · exact good3691
noncomputable section
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

theorem norm_witness (hζ : IsPrimitiveRoot ζ 311) (w : Witness) (hw : w ∈ witnesses) :
    (Algebra.norm ℤ (integerValue hζ w.v)).natAbs = w.prime := by
  have h := witnesses_good _ hw
  have e : (Algebra.norm ℤ (integerValue hζ w.v) : ℚ) = (w.signedNorm : ℚ) :=
    (Algebra.coe_norm_int _).trans (fieldNorm_of_certificate hζ _ _ (normVec_of_good h))
  exact (congrArg Int.natAbs (show Algebra.norm ℤ (integerValue hζ w.v) = w.signedNorm by exact_mod_cast e)).trans h.1

#print axioms witnesses_good
#print axioms norm_witness
end
end K124.Period311
