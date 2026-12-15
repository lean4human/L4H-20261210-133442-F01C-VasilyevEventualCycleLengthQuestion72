import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 6 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab6 : List SmallW := [
  { l := 529, y := 24, m := 122, w := 1203754648161612907062589603734091727, j := 0, a0 := 333 },
  { l := 530, y := 55, m := 210, w := 99510965637730870350033460814393171317967500178386467467226110, j := 0, a0 := 334 },
  { l := 531, y := 126, m := 223, w := 1992516331055871267186875002703795796424580667939794286494714551247, j := 1, a0 := 335 },
  { l := 532, y := 29, m := 45, w := 4943366700295, j := 0, a0 := 335 },
  { l := 533, y := 54, m := 216, w := 36502689861145939650768524866225473427008786768245316868640578407, j := 0, a0 := 336 },
  { l := 534, y := 107, m := 242, w := 2648556743226086137829434006395217664503137153614766742221721590000713667, j := 0, a0 := 336 },
  { l := 535, y := 15, m := 212, w := 1423718075617939220731667451359670670439159035072355057540124407, j := 0, a0 := 337 },
  { l := 536, y := 82, m := 404, w := 19325853982385736604216768433202624070220226647194346421277601678602405749649321378282309952267123938932007576015298395695, j := 1, a0 := 338 },
  { l := 537, y := 62, m := 154, w := 8543933447688288313487156624574599233444772925, j := 0, a0 := 338 },
  { l := 538, y := 9, m := 240, w := 274113315791972084145720509409796274540510333765938574680595378871332795, j := 0, a0 := 339 },
  { l := 539, y := 97, m := 328, w := 255775547764163246674079461122741174444197529503561404609658201112021664052946655924689001290133351, j := 1, a0 := 340 },
  { l := 540, y := 30, m := 230, w := 780041655974914875133493761495848824023678576070192495196342440689595, j := 0, a0 := 340 },
  { l := 541, y := 107, m := 225, w := 18689377208906721101193484731507442394628498825341602236743976144835, j := 0, a0 := 341 },
  { l := 542, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 341 },
  { l := 543, y := 82, m := 361, w := 12558222248725058412406837002075038409543476351686323575683474960978858971620563688823981822530247301299759, j := 0, a0 := 342 },
  { l := 544, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 343 },
  { l := 545, y := 16, m := 234, w := 13776713725745340753845882900817174198057082136549184126564302948563967, j := 0, a0 := 343 },
  { l := 546, y := 45, m := 155, w := 21224385793557793533989376183508901999463628799, j := 0, a0 := 344 },
  { l := 547, y := 55, m := 374, w := 2993194555339099314990979259559923345660851172319998484114472365388554027817707505493608831481653056751990139902, j := 1, a0 := 345 },
  { l := 548, y := 77, m := 142, w := 1186646770822053154503358185874429711480551, j := 0, a0 := 345 },
  { l := 549, y := 71, m := 341, w := 758623113045752426010871409644547025331697402679286958939252186014284479121043696132769488741249949575, j := 0, a0 := 346 },
  { l := 550, y := 109, m := 260, w := 230817144897955596819791625243296603125457829598605273292142416310709688020958, j := 1, a0 := 347 },
  { l := 551, y := 54, m := 147, w := 43115230728924289911836918888239823815966571, j := 0, a0 := 347 },
  { l := 552, y := 82, m := 270, w := 330406951470779812567774926455181897469491504338124561925987862721026022272957999, j := 0, a0 := 348 },
  { l := 553, y := 22, m := 352, w := 2214428107985003308043943726079235178304409185910495264208100035045574951430442545333023926158422021996911, j := 0, a0 := 348 },
  { l := 554, y := 82, m := 317, w := 16146577320954911816652856545658970196331278994609330586860871571294026229050871606487868538415, j := 0, a0 := 349 },
  { l := 555, y := 97, m := 418, w := 123541262004040580276013164317851500150994065258596371680786764234069402038226785815075128096055909093444991861993136889261927, j := 1, a0 := 350 },
  { l := 556, y := 71, m := 160, w := 454932757961456278215720832863011278273894023047, j := 0, a0 := 350 },
  { l := 557, y := 97, m := 241, w := 213698171503716935901504893351758098448197815228522021910352047172480871, j := 0, a0 := 351 },
  { l := 558, y := 32, m := 394, w := 9937903400034966299325552495541288568442744251169614929582429594319617067489738003709603199864123672120742971795429119, j := 1, a0 := 352 },
  { l := 559, y := 27, m := 237, w := 51534129755539375888009910393444690251445314025587641805703892401248879, j := 0, a0 := 352 },
  { l := 560, y := 36, m := 285, w := 1183662627639147448237400421109764521060895158834964509444194730411091852456411739855, j := 0, a0 := 353 },
  { l := 561, y := 86, m := 365, w := 859953237771964703061270346053046210414573092019812255319865467030681982962042373390523409755573974946668037, j := 0, a0 := 353 },
  { l := 562, y := 12, m := 352, w := 104974760470210535041658977789678492482247691896949738198225765018393796748296188158022877167428463738606, j := 0, a0 := 354 },
  { l := 563, y := 158, m := 163, w := 1817766320789171477673651816970418450470748045277, j := 0, a0 := 355 },
  { l := 564, y := 22, m := 266, w := 41333672699975066629307352780807916641096214929783384155657629530776194948497775, j := 0, a0 := 355 },
  { l := 565, y := 12, m := 286, w := 57543869339518758581118438263775956141286069113144500451628463535155763556440778194670, j := 0, a0 := 356 },
  { l := 566, y := 94, m := 358, w := 53915097283838777606617531602681519663584639203199656391560700351046717958476146734394441932614108128065519, j := 1, a0 := 357 },
  { l := 567, y := 32, m := 256, w := 35868761338477557554989438316633867599958916671487422547951093439623421875967, j := 0, a0 := 357 },
  { l := 568, y := 71, m := 294, w := 606035265351243493497549015608199434783178321323501828835427701970479028457682810806151, j := 0, a0 := 358 },
  { l := 569, y := 157, m := 289, w := 76689119196817018570009152742125380754768544770627600423834565269691105070027365048175, j := 0, a0 := 358 },
  { l := 570, y := 45, m := 163, w := 5458050938579086233251194777448719509958007193599, j := 0, a0 := 359 },
  { l := 571, y := 40, m := 265, w := 26582754066250194596301336045178868502627577159513885879850193862149544989097535, j := 0, a0 := 360 },
  { l := 572, y := 56, m := 278, w := 6160713047606637237454856233475262839675562526878821805659910686716012471594610678, j := 0, a0 := 360 },
  { l := 573, y := 54, m := 168, w := 173870168420825444630440969695304925179606047126939, j := 0, a0 := 361 },
  { l := 574, y := 126, m := 368, w := 252970119425291679467647079174931948117866358706771218796569000326727676061956463878626621502326630181677423567, j := 1, a0 := 362 },
  { l := 575, y := 36, m := 178, w := 56630720196604649663267849823108571070650346767359743, j := 0, a0 := 362 },
  { l := 576, y := 9, m := 157, w := 40564819207303340847894502572017, j := 0, a0 := 363 },
  { l := 577, y := 97, m := 309, w := 486874413213619161136806669499135089788117710248042742899910501476879744259514981384474586983, j := 1, a0 := 364 },
  { l := 578, y := 54, m := 173, w := 2793673804806630443581791674889632183736315831841499, j := 0, a0 := 364 },
  { l := 579, y := 131, m := 279, w := 11114635093549581548496706041529423537037102019210999969768034479958035262303280991, j := 0, a0 := 365 },
  { l := 580, y := 107, m := 295, w := 27243396113292747528687423162450067502881979704792747835456211782170639448257985085636547, j := 0, a0 := 365 },
  { l := 581, y := 11, m := 174, w := 5986310706507420888258158192113828170333247852215235, j := 0, a0 := 366 },
  { l := 582, y := 17, m := 177, w := 77822039184595918630048184840755259258883066682105715, j := 0, a0 := 367 },
  { l := 583, y := 95, m := 304, w := 8143884605522105665426798118658142897956831611574157927053760878257629600008411479329552255, j := 0, a0 := 367 },
  { l := 584, y := 10, m := 307, w := 98398306975775005478226883235632947951688457497000205903262219535828072913780829095068573423, j := 0, a0 := 368 },
  { l := 585, y := 104, m := 318, w := 233353116714904428312237918402446971065123046031504187642556078796004673971823387008196560008159, j := 1, a0 := 369 },
  { l := 586, y := 30, m := 182, w := 2632828652625573137228461496721937038242865660773269487, j := 0, a0 := 369 },
  { l := 587, y := 123, m := 298, w := 5827269803926923010898241017101378407386108143448096752149743261428238391602462584618775, j := 0, a0 := 370 },
  { l := 588, y := 126, m := 194, w := 6154334135629890440183213670569582147839060775102528740303, j := 0, a0 := 370 }
]

theorem smallTab6_c0 : ((smallTab6.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c1 : ((smallTab6.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c2 : ((smallTab6.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c3 : ((smallTab6.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c4 : ((smallTab6.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c5 : ((smallTab6.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c6 : ((smallTab6.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c7 : ((smallTab6.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c8 : ((smallTab6.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c9 : ((smallTab6.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c10 : ((smallTab6.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c11 : ((smallTab6.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c12 : ((smallTab6.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c13 : ((smallTab6.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c14 : ((smallTab6.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c15 : ((smallTab6.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c16 : ((smallTab6.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c17 : ((smallTab6.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c18 : ((smallTab6.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c19 : ((smallTab6.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c20 : ((smallTab6.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c21 : ((smallTab6.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c22 : ((smallTab6.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c23 : ((smallTab6.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c24 : ((smallTab6.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c25 : ((smallTab6.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c26 : ((smallTab6.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c27 : ((smallTab6.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c28 : ((smallTab6.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c29 : ((smallTab6.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c30 : ((smallTab6.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c31 : ((smallTab6.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c32 : ((smallTab6.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c33 : ((smallTab6.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c34 : ((smallTab6.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c35 : ((smallTab6.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c36 : ((smallTab6.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c37 : ((smallTab6.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c38 : ((smallTab6.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c39 : ((smallTab6.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c40 : ((smallTab6.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c41 : ((smallTab6.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c42 : ((smallTab6.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c43 : ((smallTab6.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c44 : ((smallTab6.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c45 : ((smallTab6.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c46 : ((smallTab6.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c47 : ((smallTab6.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c48 : ((smallTab6.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c49 : ((smallTab6.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c50 : ((smallTab6.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c51 : ((smallTab6.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c52 : ((smallTab6.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c53 : ((smallTab6.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c54 : ((smallTab6.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c55 : ((smallTab6.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c56 : ((smallTab6.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c57 : ((smallTab6.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c58 : ((smallTab6.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_c59 : ((smallTab6.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab6_ok : smallTab6.all smallOK = true := by
  have h60 : (smallTab6.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab6 smallOK 59 1 smallTab6_c59 h60
  have h58 := list_all_chunk smallTab6 smallOK 58 1 smallTab6_c58 h59
  have h57 := list_all_chunk smallTab6 smallOK 57 1 smallTab6_c57 h58
  have h56 := list_all_chunk smallTab6 smallOK 56 1 smallTab6_c56 h57
  have h55 := list_all_chunk smallTab6 smallOK 55 1 smallTab6_c55 h56
  have h54 := list_all_chunk smallTab6 smallOK 54 1 smallTab6_c54 h55
  have h53 := list_all_chunk smallTab6 smallOK 53 1 smallTab6_c53 h54
  have h52 := list_all_chunk smallTab6 smallOK 52 1 smallTab6_c52 h53
  have h51 := list_all_chunk smallTab6 smallOK 51 1 smallTab6_c51 h52
  have h50 := list_all_chunk smallTab6 smallOK 50 1 smallTab6_c50 h51
  have h49 := list_all_chunk smallTab6 smallOK 49 1 smallTab6_c49 h50
  have h48 := list_all_chunk smallTab6 smallOK 48 1 smallTab6_c48 h49
  have h47 := list_all_chunk smallTab6 smallOK 47 1 smallTab6_c47 h48
  have h46 := list_all_chunk smallTab6 smallOK 46 1 smallTab6_c46 h47
  have h45 := list_all_chunk smallTab6 smallOK 45 1 smallTab6_c45 h46
  have h44 := list_all_chunk smallTab6 smallOK 44 1 smallTab6_c44 h45
  have h43 := list_all_chunk smallTab6 smallOK 43 1 smallTab6_c43 h44
  have h42 := list_all_chunk smallTab6 smallOK 42 1 smallTab6_c42 h43
  have h41 := list_all_chunk smallTab6 smallOK 41 1 smallTab6_c41 h42
  have h40 := list_all_chunk smallTab6 smallOK 40 1 smallTab6_c40 h41
  have h39 := list_all_chunk smallTab6 smallOK 39 1 smallTab6_c39 h40
  have h38 := list_all_chunk smallTab6 smallOK 38 1 smallTab6_c38 h39
  have h37 := list_all_chunk smallTab6 smallOK 37 1 smallTab6_c37 h38
  have h36 := list_all_chunk smallTab6 smallOK 36 1 smallTab6_c36 h37
  have h35 := list_all_chunk smallTab6 smallOK 35 1 smallTab6_c35 h36
  have h34 := list_all_chunk smallTab6 smallOK 34 1 smallTab6_c34 h35
  have h33 := list_all_chunk smallTab6 smallOK 33 1 smallTab6_c33 h34
  have h32 := list_all_chunk smallTab6 smallOK 32 1 smallTab6_c32 h33
  have h31 := list_all_chunk smallTab6 smallOK 31 1 smallTab6_c31 h32
  have h30 := list_all_chunk smallTab6 smallOK 30 1 smallTab6_c30 h31
  have h29 := list_all_chunk smallTab6 smallOK 29 1 smallTab6_c29 h30
  have h28 := list_all_chunk smallTab6 smallOK 28 1 smallTab6_c28 h29
  have h27 := list_all_chunk smallTab6 smallOK 27 1 smallTab6_c27 h28
  have h26 := list_all_chunk smallTab6 smallOK 26 1 smallTab6_c26 h27
  have h25 := list_all_chunk smallTab6 smallOK 25 1 smallTab6_c25 h26
  have h24 := list_all_chunk smallTab6 smallOK 24 1 smallTab6_c24 h25
  have h23 := list_all_chunk smallTab6 smallOK 23 1 smallTab6_c23 h24
  have h22 := list_all_chunk smallTab6 smallOK 22 1 smallTab6_c22 h23
  have h21 := list_all_chunk smallTab6 smallOK 21 1 smallTab6_c21 h22
  have h20 := list_all_chunk smallTab6 smallOK 20 1 smallTab6_c20 h21
  have h19 := list_all_chunk smallTab6 smallOK 19 1 smallTab6_c19 h20
  have h18 := list_all_chunk smallTab6 smallOK 18 1 smallTab6_c18 h19
  have h17 := list_all_chunk smallTab6 smallOK 17 1 smallTab6_c17 h18
  have h16 := list_all_chunk smallTab6 smallOK 16 1 smallTab6_c16 h17
  have h15 := list_all_chunk smallTab6 smallOK 15 1 smallTab6_c15 h16
  have h14 := list_all_chunk smallTab6 smallOK 14 1 smallTab6_c14 h15
  have h13 := list_all_chunk smallTab6 smallOK 13 1 smallTab6_c13 h14
  have h12 := list_all_chunk smallTab6 smallOK 12 1 smallTab6_c12 h13
  have h11 := list_all_chunk smallTab6 smallOK 11 1 smallTab6_c11 h12
  have h10 := list_all_chunk smallTab6 smallOK 10 1 smallTab6_c10 h11
  have h9 := list_all_chunk smallTab6 smallOK 9 1 smallTab6_c9 h10
  have h8 := list_all_chunk smallTab6 smallOK 8 1 smallTab6_c8 h9
  have h7 := list_all_chunk smallTab6 smallOK 7 1 smallTab6_c7 h8
  have h6 := list_all_chunk smallTab6 smallOK 6 1 smallTab6_c6 h7
  have h5 := list_all_chunk smallTab6 smallOK 5 1 smallTab6_c5 h6
  have h4 := list_all_chunk smallTab6 smallOK 4 1 smallTab6_c4 h5
  have h3 := list_all_chunk smallTab6 smallOK 3 1 smallTab6_c3 h4
  have h2 := list_all_chunk smallTab6 smallOK 2 1 smallTab6_c2 h3
  have h1 := list_all_chunk smallTab6 smallOK 1 1 smallTab6_c1 h2
  have h0 := list_all_chunk smallTab6 smallOK 0 1 smallTab6_c0 h1
  simpa using h0

end Q281L
