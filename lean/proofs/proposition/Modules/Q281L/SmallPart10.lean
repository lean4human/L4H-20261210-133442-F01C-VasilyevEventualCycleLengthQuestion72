import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart09

/-! Explicit plain cycles for lengths 369 to 388, part 10 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart10 : List SmallW := [
  { l := 369, y := 22, m := 196, w := 46292103090391420897519626744551267545511207282988495110511, j := 0, a0 := 232 },
  { l := 370, y := 9, m := 245, w := 19709431028354199709561993017581899948642833199397747114018263593090150331, j := 0, a0 := 233 },
  { l := 371, y := 54, m := 147, w := 44601490397061563195721493602647097187693275, j := 0, a0 := 234 },
  { l := 372, y := 30, m := 236, w := 54268575843601784227752851694142796080519773110390688297705905175134139, j := 0, a0 := 234 },
  { l := 373, y := 11, m := 245, w := 23665843655884886918694819136112759683510160912432145886711557364647706103, j := 0, a0 := 235 },
  { l := 374, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 235 },
  { l := 375, y := 30, m := 221, w := 1573173062073020371872274385537454827759883391404178007109559910383, j := 0, a0 := 236 },
  { l := 376, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 237 },
  { l := 377, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 237 },
  { l := 378, y := 20, m := 232, w := 391577341294991000754125158178300856410577112197235185483682303259647, j := 0, a0 := 238 },
  { l := 379, y := 28, m := 157, w := 86469341043209703616177920440897440783694477307, j := 0, a0 := 239 },
  { l := 380, y := 50, m := 151, w := 645222142908813731667996200439766633641009243, j := 0, a0 := 239 },
  { l := 381, y := 90, m := 159, w := 267135857013824299535926659489109343172928930623, j := 0, a0 := 240 },
  { l := 382, y := 23, m := 274, w := 4719191178492013397259198754344761953345231988455882267344069213902459366402918333, j := 1, a0 := 241 },
  { l := 383, y := 26, m := 152, w := 2679160131902769345485620313741352055438963635, j := 0, a0 := 241 },
  { l := 384, y := 12, m := 155, w := 21408715390589398532786939598799777419917000430, j := 0, a0 := 242 },
  { l := 385, y := 73, m := 118, w := 92725945008277812788242867660322740, j := 0, a0 := 242 },
  { l := 386, y := 82, m := 345, w := 15651692529354833285160230891750452062261567172286180243535995581624493011662394691067860209247452954159, j := 0, a0 := 243 },
  { l := 387, y := 34, m := 153, w := 647810370068553270253973259373222703931375607, j := 0, a0 := 244 },
  { l := 388, y := 75, m := 177, w := 1285931939519136129761927734754492494327398553022509, j := 0, a0 := 244 }
]

theorem smallPart10_c0 : ((smallPart10.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c1 : ((smallPart10.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c2 : ((smallPart10.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c3 : ((smallPart10.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c4 : ((smallPart10.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c5 : ((smallPart10.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c6 : ((smallPart10.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c7 : ((smallPart10.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c8 : ((smallPart10.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c9 : ((smallPart10.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c10 : ((smallPart10.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c11 : ((smallPart10.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c12 : ((smallPart10.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c13 : ((smallPart10.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c14 : ((smallPart10.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c15 : ((smallPart10.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c16 : ((smallPart10.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c17 : ((smallPart10.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c18 : ((smallPart10.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_c19 : ((smallPart10.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart10_ok : smallPart10.all smallOK = true := by
  have h20 : (smallPart10.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart10 smallOK 19 1 smallPart10_c19 h20
  have h18 := list_all_chunk smallPart10 smallOK 18 1 smallPart10_c18 h19
  have h17 := list_all_chunk smallPart10 smallOK 17 1 smallPart10_c17 h18
  have h16 := list_all_chunk smallPart10 smallOK 16 1 smallPart10_c16 h17
  have h15 := list_all_chunk smallPart10 smallOK 15 1 smallPart10_c15 h16
  have h14 := list_all_chunk smallPart10 smallOK 14 1 smallPart10_c14 h15
  have h13 := list_all_chunk smallPart10 smallOK 13 1 smallPart10_c13 h14
  have h12 := list_all_chunk smallPart10 smallOK 12 1 smallPart10_c12 h13
  have h11 := list_all_chunk smallPart10 smallOK 11 1 smallPart10_c11 h12
  have h10 := list_all_chunk smallPart10 smallOK 10 1 smallPart10_c10 h11
  have h9 := list_all_chunk smallPart10 smallOK 9 1 smallPart10_c9 h10
  have h8 := list_all_chunk smallPart10 smallOK 8 1 smallPart10_c8 h9
  have h7 := list_all_chunk smallPart10 smallOK 7 1 smallPart10_c7 h8
  have h6 := list_all_chunk smallPart10 smallOK 6 1 smallPart10_c6 h7
  have h5 := list_all_chunk smallPart10 smallOK 5 1 smallPart10_c5 h6
  have h4 := list_all_chunk smallPart10 smallOK 4 1 smallPart10_c4 h5
  have h3 := list_all_chunk smallPart10 smallOK 3 1 smallPart10_c3 h4
  have h2 := list_all_chunk smallPart10 smallOK 2 1 smallPart10_c2 h3
  have h1 := list_all_chunk smallPart10 smallOK 1 1 smallPart10_c1 h2
  have h0 := list_all_chunk smallPart10 smallOK 0 1 smallPart10_c0 h1
  simpa using h0

end Q281L
