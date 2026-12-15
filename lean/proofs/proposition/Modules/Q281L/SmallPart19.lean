import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart18

/-! Explicit plain cycles for lengths 549 to 568, part 19 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart19 : List SmallW := [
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
  { l := 568, y := 71, m := 294, w := 606035265351243493497549015608199434783178321323501828835427701970479028457682810806151, j := 0, a0 := 358 }
]

theorem smallPart19_c0 : ((smallPart19.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c1 : ((smallPart19.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c2 : ((smallPart19.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c3 : ((smallPart19.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c4 : ((smallPart19.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c5 : ((smallPart19.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c6 : ((smallPart19.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c7 : ((smallPart19.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c8 : ((smallPart19.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c9 : ((smallPart19.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c10 : ((smallPart19.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c11 : ((smallPart19.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c12 : ((smallPart19.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c13 : ((smallPart19.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c14 : ((smallPart19.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c15 : ((smallPart19.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c16 : ((smallPart19.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c17 : ((smallPart19.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c18 : ((smallPart19.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_c19 : ((smallPart19.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart19_ok : smallPart19.all smallOK = true := by
  have h20 : (smallPart19.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart19 smallOK 19 1 smallPart19_c19 h20
  have h18 := list_all_chunk smallPart19 smallOK 18 1 smallPart19_c18 h19
  have h17 := list_all_chunk smallPart19 smallOK 17 1 smallPart19_c17 h18
  have h16 := list_all_chunk smallPart19 smallOK 16 1 smallPart19_c16 h17
  have h15 := list_all_chunk smallPart19 smallOK 15 1 smallPart19_c15 h16
  have h14 := list_all_chunk smallPart19 smallOK 14 1 smallPart19_c14 h15
  have h13 := list_all_chunk smallPart19 smallOK 13 1 smallPart19_c13 h14
  have h12 := list_all_chunk smallPart19 smallOK 12 1 smallPart19_c12 h13
  have h11 := list_all_chunk smallPart19 smallOK 11 1 smallPart19_c11 h12
  have h10 := list_all_chunk smallPart19 smallOK 10 1 smallPart19_c10 h11
  have h9 := list_all_chunk smallPart19 smallOK 9 1 smallPart19_c9 h10
  have h8 := list_all_chunk smallPart19 smallOK 8 1 smallPart19_c8 h9
  have h7 := list_all_chunk smallPart19 smallOK 7 1 smallPart19_c7 h8
  have h6 := list_all_chunk smallPart19 smallOK 6 1 smallPart19_c6 h7
  have h5 := list_all_chunk smallPart19 smallOK 5 1 smallPart19_c5 h6
  have h4 := list_all_chunk smallPart19 smallOK 4 1 smallPart19_c4 h5
  have h3 := list_all_chunk smallPart19 smallOK 3 1 smallPart19_c3 h4
  have h2 := list_all_chunk smallPart19 smallOK 2 1 smallPart19_c2 h3
  have h1 := list_all_chunk smallPart19 smallOK 1 1 smallPart19_c1 h2
  have h0 := list_all_chunk smallPart19 smallOK 0 1 smallPart19_c0 h1
  simpa using h0

end Q281L
